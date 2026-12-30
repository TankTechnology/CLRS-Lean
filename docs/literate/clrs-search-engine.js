/* Run the pinned Verso ranking code in a worker. Only the rendered candidates
   cross the thread boundary for header searches. */
import {computeCandidates, clrsCore, clrsNames} from './-verso-search/search-box.js';
import {searchPriorities} from './-verso-search/domain-mappers.js';

const root = new URL('-verso-search/', import.meta.url);
const cache = new Map();
let pending;

// The first worker message starts downloads while this module is loading.
// Consume only the names pinned in this version of the search adapter.
export function prime(responses) {
  pending = responses;
}

function load(file, prepare = value => value) {
  if (!cache.has(file)) {
    const early = pending?.get(file);
    if (early) pending.delete(file);
    const task = (early || fetch(new URL(file, root))).then(response => {
      if (!response?.ok) throw new Error('Missing search asset');
      return response.json();
    }).then(prepare).catch(error => {
      cache.delete(file);
      throw error;
    });
    cache.set(file, task);
  }
  return cache.get(file);
}

function names() {
  return load(clrsNames, ([paths, groups, categories = {}]) => {
    const mappedData = Object.create(null);
    const book = [];
    const kinds = new Map();
    for (const [domainId, rows] of Object.entries(groups)) {
      for (const [i, [searchKey, path, id]] of rows.entries()) {
        const anchor = id ?? searchKey.replace(/[^A-Za-z0-9_]/gu, '___');
        const address = paths[path] + '#' + anchor;
        (mappedData[searchKey] ??= []).push({searchKey, domainId, address});
        if (domainId === 'VersoHtml.constant') {
          const kind = categories.kinds?.[i];
          if (kind === 't' || kind === 'd') kinds.set(address, kind === 't' ? 'theorem' : 'definition');
        } else if (domainId === 'VersoHtml.module' && categories.pages?.[path]) {
          const [category, title] = categories.pages[path];
          kinds.set(address, category);
          book.push({category, title, address: paths[path], domainId});
        }
      }
    }
    const preparedData = Object.keys(mappedData).map(name => fuzzysort.prepare(name));
    return {mappedData, preparedData, kinds, book};
  });
}

function createIndex({index, refs, branches}) {
  const loaded = elasticlunr.Index.load(index);
  const search = loaded.search.bind(loaded);
  loaded.search = (query, config) => {
    const hits = search(query, config);
    for (const hit of hits) hit.ref = refs[hit.ref.slice(1)];
    return hits;
  };
  return {loaded, branches};
}

async function fullText(query) {
  const {loaded, branches} = await load(clrsCore, createIndex);
  const terms = loaded.pipeline.run(elasticlunr.tokenizer(query));
  // The manifest is ordered parent first. A broad prefix needs every matching
  // descendant, and a narrow prefix needs its parent paths for traversal.
  const needed = Object.entries(branches).filter(([prefix]) =>
    terms.some(term => term.startsWith(prefix) || prefix.startsWith(term)));
  const parts = await Promise.all(needed.map(([, file]) => load(file)));
  for (const [i, [prefix]] of needed.entries()) {
    for (const [field, branch] of Object.entries(parts[i])) {
      let cursor = loaded.index[field].root;
      for (const ch of prefix.slice(0, -1)) cursor = cursor[ch];
      cursor[prefix.at(-1)] = branch;
    }
  }
  return loaded;
}

async function rank(query, docPriorities) {
  const [semantic, text] = await Promise.allSettled([names(), fullText(query)]);
  if (!semantic.value && !text.value) throw new Error('Search data unavailable');
  const candidates = computeCandidates(query, {
    preparedData: [], mappedData: {}, ...semantic.value, searchIndex: text.value,
    searchPriorities, docPriorities,
  });
  const warning = !text.value ? 'Full-text results unavailable.' :
    !semantic.value ? 'Name results unavailable.' : '';
  return {query, candidates, warning, kinds: semantic.value?.kinds};
}

// Book pages have human titles and chapter numbers, unlike the Lean module
// identifiers in Verso's fuzzy index. Browse them in reading order.
async function bookResults(query, page, limit) {
  const {book} = await names();
  const words = query.toLowerCase().replace(/^§\s*/, '').split(/[\s_-]+/).filter(Boolean);
  const entries = book.filter(({category, title}) =>
    category === page.category && words.every(word => {
      if (!/^\d+(?:\.\d+)?$/.test(word)) return title.toLowerCase().includes(word);
      const number = title.match(/\d+(?:\.\d+)?/)?.[0];
      return number === word || number?.startsWith(word + '.');
    }));
  const total = entries.length;
  const matches = entries.slice(page.offset, page.offset + limit).map(({title, domainId, address, category}) => ({
    kind: 'semantic', category, searchable: {searchKey: title, domainId, address},
    fuzzysortResult: {target: title, parts: [title]},
  }));
  return {matches, total, filtered: total, warning: '', counts: null};
}

function transferable(hit) {
  if (hit.kind !== 'semantic') return hit;
  // Fuzzysort results carry methods and are not structured-cloneable.
  const result = hit.fuzzysortResult;
  return {...hit, fuzzysortResult: {target: result.target, parts: result.highlight(v => ({v}))}};
}

// Keep one complete ranking for pagination and filter changes on the standalone
// page. Do not cache degraded results: failed shards should retry on next input.
let previous;
export async function search({query, limit, page, docPriorities}) {
  if (page?.category === 'chapter' || page?.category === 'section') {
    return bookResults(query, page, limit);
  }
  const ranked = page && previous?.query === query ? previous : await rank(query, docPriorities);
  const {candidates, warning, kinds} = ranked;
  const total = candidates.length;
  if (!page) return {matches: candidates.slice(0, limit).map(transferable), total, warning};
  previous = warning ? undefined : ranked;
  const counts = {fullText: 0, domains: {}};
  const matches = [];
  let filtered = 0;
  for (const hit of candidates) {
    const category = kinds?.get(hit.kind === 'semantic' ? hit.searchable.address : hit.textMatch.ref);
    if (page.category && category !== page.category) continue;
    if (hit.kind === 'semantic') {
      const domain = hit.searchable.domainId;
      counts.domains[domain] = (counts.domains[domain] ?? 0) + 1;
      if (!page.domains.includes(domain)) continue;
    } else {
      counts.fullText++;
      if (!page.fullText) continue;
    }
    if (filtered++ >= page.offset && matches.length < limit) {
      matches.push({...transferable(hit), category});
    }
  }
  return {matches, counts, filtered, total, warning};
}
