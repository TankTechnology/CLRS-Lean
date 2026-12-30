/* Run the pinned Verso ranking code in a worker. Only the rendered candidates
   cross the thread boundary for header searches. */
import {computeCandidates, clrsCore, clrsNames} from './-verso-search/search-box.js';
import {searchPriorities} from './-verso-search/domain-mappers.js';

const root = new URL('-verso-search/', import.meta.url);
const cache = new Map();

function load(file, prepare = value => value) {
  if (!cache.has(file)) {
    const task = fetch(new URL(file, root)).then(response => {
      if (!response.ok) throw new Error('Missing search asset');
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
  return load(clrsNames, ([paths, groups]) => {
    const mappedData = Object.create(null);
    for (const [domainId, rows] of Object.entries(groups)) {
      for (const [searchKey, path, id] of rows) {
        const anchor = id ?? searchKey.replace(/[^A-Za-z0-9_]/gu, '___');
        const address = paths[path] + '#' + anchor;
        (mappedData[searchKey] ??= []).push({searchKey, domainId, address});
      }
    }
    const preparedData = Object.keys(mappedData).map(name => fuzzysort.prepare(name));
    return {mappedData, preparedData};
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
  return {query, candidates, warning};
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
  const ranked = page && previous?.query === query ? previous : await rank(query, docPriorities);
  const {candidates, warning} = ranked;
  const total = candidates.length;
  if (!page) return {matches: candidates.slice(0, limit).map(transferable), total, warning};
  previous = warning ? undefined : ranked;
  const counts = {fullText: 0, domains: {}};
  const matches = [];
  let filtered = 0;
  for (const hit of candidates) {
    if (hit.kind === 'semantic') {
      const domain = hit.searchable.domainId;
      counts.domains[domain] = (counts.domains[domain] ?? 0) + 1;
      if (!page.domains.includes(domain)) continue;
    } else {
      counts.fullText++;
      if (!page.fullText) continue;
    }
    if (filtered++ >= page.offset && matches.length < limit) matches.push(transferable(hit));
  }
  return {matches, counts, filtered, total, warning};
}
