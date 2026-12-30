/* Keep Verso's search filters and result links. Only the current batch of
   matches and snippets needs to cross the worker and network boundaries. */
import {domainMappers} from './-verso-search/domain-mappers.js';
import {renderCandidateLi} from './-verso-search/search-box.js';

const batchSize = 30;
const textSnippet = {header: 60, content: 60, maxSnippets: 5};
const labels = {chapter: 'Chapter', section: 'Section', definition: 'Definition', theorem: 'Theorem'};

function typeSelector(list, refresh) {
  const input = document.getElementById('search-page-input');
  const sources = document.querySelector('.search-page-filters');
  const label = document.createElement('label');
  label.className = 'clrs-result-type';
  const select = document.createElement('select');
  select.id = 'clrs-search-type';
  select.append(new Option('All results', ''));
  for (const [key, title] of Object.entries(labels)) select.append(new Option(title + 's', key));
  label.append('Result type', select);
  input.after(label);
  const update = () => {
    const browse = select.value === 'chapter' || select.value === 'section';
    sources.hidden = browse;
    input.placeholder = browse ? 'Find a title or number…' : 'Search…';
  };
  const initial = new URL(location.href).searchParams.get('type');
  if (Object.hasOwn(labels, initial)) select.value = initial;
  update();
  select.addEventListener('change', () => {
    const url = new URL(location.href);
    if (select.value) url.searchParams.set('type', select.value);
    else url.searchParams.delete('type');
    history.replaceState(history.state, '', url);
    update();
    refresh(input.value.trim(), list);
  });
  return select;
}

async function renderHit(hit, query) {
  const item = await renderCandidateLi(hit, {
    domainMappers, filter: query, document, textSnippet, asOption: false,
  });
  if (!item || !hit.category) return item;
  item.dataset.resultType = hit.category;
  const source = item.querySelector('.domain');
  const title = labels[hit.category];
  source.textContent = hit.kind === 'fullText' ? title + ' · ' + source.textContent : title;
  item.title = title;
  return item;
}

export function createResultList({filters, setCount, updateFilters}) {
  let token = 0;
  let type;
  let results;
  const more = document.createElement('button');
  more.type = 'button';
  more.className = 'clrs-more-results';

  function cancel() {
    ++token;
    more.remove();
    more.onclick = null;
    // Drop stale links immediately, including during the input debounce.
    results?.replaceChildren();
    setCount('Searching…', true);
  }

  async function render(query, list, offset = 0) {
    results = list;
    type ??= typeSelector(list, render);
    const category = type.value;
    const request = ++token;
    if (!offset) {
      list.replaceChildren();
      more.remove();
      if (!query && category !== 'chapter' && category !== 'section') {
        setCount('Type a query in the search box to see results.', true);
        updateFilters(null);
        return;
      }
      setCount('Searching…', true);
    }
    more.disabled = true;
    const page = {offset, category, fullText: filters.fullText, domains: [...filters.domains]};
    try {
      const result = await window.clrsSearch(query, batchSize, page);
      if (request !== token) return;
      const {matches, counts, filtered, total, warning} = result;
      updateFilters(counts);
      const count = filtered === total ? total : filtered + ' of ' + total;
      const summary = count + (total === 1 ? ' result' : ' results');
      setCount(summary + (warning ? ' · ' + warning : ''));
      // Render in parallel so distinct snippet buckets load concurrently.
      const items = await Promise.all(matches.map(hit => renderHit(hit, query)));
      if (request !== token) return;
      if (items.includes(null)) throw new Error('Missing search snippet');
      const next = offset + items.length;
      list.append(...items);
      if (offset) items[0]?.querySelector('a')?.focus();
      if (!warning && next >= filtered) {
        more.remove();
        return;
      }
      more.textContent = warning ? 'Retry search' : 'Show more results (' + next + ' of ' + filtered + ')';
      more.onclick = () => render(query, list, warning ? 0 : next);
    } catch {
      if (request !== token) return;
      setCount('Could not load search results.', true);
      more.textContent = 'Retry search';
      more.onclick = () => render(query, list, offset);
    }
    more.disabled = false;
    list.after(more);
  }

  return {render, cancel};
}
