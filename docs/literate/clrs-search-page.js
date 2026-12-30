/* Keep Verso's search filters and result links. Only the current batch of
   matches and snippets needs to cross the worker and network boundaries. */
import {domainMappers} from './-verso-search/domain-mappers.js';
import {renderCandidateLi} from './-verso-search/search-box.js';

const batchSize = 30;
const textSnippet = {header: 60, content: 60, maxSnippets: 5};

export function createResultList({filters, setCount, updateFilters}) {
  let token = 0;
  const more = document.createElement('button');
  more.type = 'button';
  more.className = 'clrs-more-results';

  function cancel() {
    ++token;
    more.remove();
    more.onclick = null;
  }

  async function render(query, list, offset = 0) {
    const request = ++token;
    if (!offset) {
      list.replaceChildren();
      more.remove();
      if (!query) {
        setCount('Type a query in the search box to see results.', true);
        updateFilters(null);
        return;
      }
      setCount('Searching…', true);
    }
    more.disabled = true;
    const page = {offset, fullText: filters.fullText, domains: [...filters.domains]};
    try {
      const result = await window.clrsSearch(query, batchSize, page);
      if (request !== token) return;
      const {matches, counts, filtered, total, warning} = result;
      updateFilters(counts);
      const count = filtered === total ? total : filtered + ' of ' + total;
      const summary = count + (total === 1 ? ' result' : ' results');
      setCount(summary + (warning ? ' · ' + warning : ''));
      // Render in parallel so distinct snippet buckets load concurrently.
      const items = await Promise.all(matches.map(hit => renderCandidateLi(hit, {
        domainMappers, filter: query, document, textSnippet, asOption: false,
      })));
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
