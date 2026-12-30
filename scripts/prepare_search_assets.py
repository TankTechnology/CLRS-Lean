"""Adapt the pinned Verso search component for lazy, responsive book search."""
import json
from pathlib import Path


def _replace(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f'Verso search hook changed: {old!r}')
    return text.replace(old, new, 1)


def _compact_index(text: str) -> str:
    """Intern repeated document URLs without changing posting order or ranking."""
    prefix = 'const __verso_searchIndexData = '
    if not text.startswith(prefix):
        raise ValueError('Unexpected Verso search index prefix')
    data, end = json.JSONDecoder().raw_decode(text, len(prefix))
    if not text.startswith(';', end) or not all(marker in text[end:] for marker in (
        'elasticlunr.Index.load(__verso_searchIndexData)', 'window.searchIndex =', 'window.searchIndexVersion ='
    )):
        raise ValueError('Unexpected Verso search index loader')
    if not isinstance(data, dict) or data.get('pipeline') != ['trimmer', 'stopWordFilter', 'stemmer']:
        raise ValueError('Verso pipeline differs from the default search highlighter')
    store = data.get('documentStore')
    if not isinstance(store, dict) or not all(isinstance(store.get(k), dict) for k in ('docInfo', 'docs')):
        raise ValueError('Invalid Verso document store')
    refs = list(store['docInfo'])
    # Integer-like property names would change JS enumeration order on score ties.
    keys = {ref: f'd{i}' for i, ref in enumerate(refs)}
    if str(store.get('length')) != str(len(keys)) or store['docs'].keys() != keys.keys():
        raise ValueError('Inconsistent Verso search document store')

    def intern(table):
        if not isinstance(table, dict):
            raise ValueError('Invalid Verso posting table')
        try:
            return {keys[ref]: entry for ref, entry in table.items()}
        except KeyError as exc:
            raise ValueError(f'Unknown Verso document in posting: {exc}') from exc

    for field in ('docInfo', 'docs'):
        store[field] = intern(store[field])
    if not isinstance(data.get('index'), dict) or not data['index']:
        raise ValueError('Missing Verso search fields')
    for field in data['index'].values():
        if not isinstance(field, dict) or 'root' not in field:
            raise ValueError('Missing Verso posting root')
        nodes = [field['root']]
        while nodes:
            node = nodes.pop()
            if not isinstance(node, dict):
                raise ValueError('Invalid Verso posting node')
            if 'docs' in node:
                node['docs'] = intern(node['docs'])
            nodes.extend(child for key, child in node.items() if key not in ('df', 'docs'))
    # JSON.parse avoids compiling a multi-megabyte JavaScript object literal.
    encoded = json.dumps(data, separators=(',', ':')).replace('\\', '\\\\').replace("'", "\\'")
    # Convert back before Verso computes priorities, fetches snippets or builds links.
    return prefix + f"JSON.parse('{encoded}')" + text[end:] + '''
if (window.searchIndex) {
    const refs = ''' + json.dumps(refs, separators=(',', ':')) + ''';
    const search = window.searchIndex.search.bind(window.searchIndex);
    window.searchIndex.search = (...args) => {
        const hits = search(...args);
        for (const hit of hits) hit.ref = refs[hit.ref.slice(1)];
        return hits;
    };
}
'''


def _adapt_box(text: str) -> str:
    text = _replace(text, 'const searchIndex =', 'let searchIndex =')
    text = _replace(text, 'const docContents =', 'let docContents =')
    # Verso already prefills textContent. setValue also moves the selection,
    # stealing focus from the result and loading xref.json on every ?terms= link.
    text = _replace(text, 'this.setValue(query);', 'this.filter = query;')
    needle = 'this.comboboxNode.addEventListener("keyup", this.onComboboxKeyUp.bind(this));'
    text = _replace(text, needle, needle + '''
        // CLRS input handling: paste, touch keyboards and independent index loads.
        this.comboboxNode.addEventListener("input", this.onComboboxKeyUp.bind(this));
        window.clrsAttachSearch?.(this.comboboxNode, data => {
            this.mappedData = dataToSearchableMap(data, this.domainMappers);
            this.preparedData = Object.keys(this.mappedData).map(name => fuzzysort.prepare(name));
        }, () => {
            searchIndex = window.searchIndex;
            docContents = window.docContents;
        }, () => {
            if (this.listboxHasVisualFocus) return;
            this.filter = null;
            this.onComboboxKeyUp(new KeyboardEvent("keyup"));
        });''')
    # Empty queries and blur must also invalidate earlier asynchronous renders.
    text = _replace(text, 'this.requestCounter += 1;', '')
    text = _replace(text, 'async filterOptions() {', 'async filterOptions() {\n        this.requestCounter++;')
    text = _replace(text, 'onComboboxBlur() {', 'onComboboxBlur() {\n        this.requestCounter++;')
    text = _replace(text, 'case "Escape":', 'case "Escape":\n                this.requestCounter++;')
    text = _replace(text, 'await this.filterOptions();\n        this.setVisualFocusCombobox();',
                    '''await this.filterOptions();
        if (document.activeElement !== this.comboboxNode) return;
        this.setVisualFocusCombobox();''')
    needle = 'const option = await this.filterOptions();'
    text = _replace(text, needle, '''const pending = this.filterOptions();
                    const request = this.requestCounter;
                    const option = await pending;
                    if (request !== this.requestCounter || document.activeElement !== this.comboboxNode) return;''')
    # As on Verso's standalone search page, start snippet requests together.
    needle = 'const shownCandidates = candidates.slice(0, 30);'
    text = _replace(text, needle, needle + '''
        for (const hit of shownCandidates) {
            if (hit.kind === "fullText") loadBucket(hit.textMatch.ref);
        }''')
    text = _replace(text, 'document.head.appendChild(script);', '''script.onerror = () => {
        delete docContents[bucket];
        promise.resolve({});
    };
    document.head.appendChild(script);''')
    needle = 'const doc = await getDocContents(match.ref);'
    text = _replace(text, needle, needle + '\n    if (!doc) return null;')
    text = _replace(text, 'if (i === 0) firstOption = searchResult;', 'firstOption ??= searchResult;')
    return _replace(text, 'if (i === shownCandidates.length - 1) lastOption = searchResult;',
                    'lastOption = searchResult;')


def _adapt_highlight(text: str) -> str:
    """Highlight each section once and leave unmatched Lean text nodes intact."""
    # Destination links with ?terms= need only the default tokenizer.
    text = _replace(text, '    .searchIndex;', '    .searchIndex ?? elasticlunr();')
    text = _replace(text, 'document.querySelectorAll("main section")',
                    'document.querySelectorAll("main section:not(main section section)")')
    start = text.index('    // Function to highlight text in a text node')
    end = text.index('    /** Function to traverse DOM', start)
    # Keep query strings and source code as text. Avoid reparsing every node
    # through innerHTML and rescanning siblings to register event listeners.
    return text[:start] + '''
    const stems = Object.keys(searchTerms).sort((a, b) => b.length - a.length);
    function highlightTextNode(node) {
        const text = node.textContent;
        if (!text.trim()) return;
        let fragment;
        let offset = 0;
        for (const token of tokenizeText(text)) {
            const stem = stems.find(s => expandHlMatches ? token.stem.startsWith(s) : token.stem === s);
            if (!stem) continue;
            fragment ??= document.createDocumentFragment();
            const mark = document.createElement("span");
            mark.className = "text-search-results";
            mark.title = 'Result for “' + searchTerms[stem] + '”';
            mark.textContent = token.original;
            mark.addEventListener("click", () => {
                currentHighlightIndex = allHighlights.indexOf(mark);
                updateNavigationState();
            });
            fragment.append(text.slice(offset, token.start), mark);
            offset = token.end;
        }
        if (fragment) {
            fragment.append(text.slice(offset));
            node.replaceWith(fragment);
        }
    }

''' + text[end:]


def prepare_search_assets(site: Path) -> None:
    folder = site / '-verso-search'
    box = folder / 'search-box.js'
    if not box.is_file():
        return
    text = box.read_text()
    if 'window.clrsAttachSearch' in text:
        return
    init = folder / 'search-init.js'
    index = folder / 'searchIndex.js'
    highlight = folder / 'search-highlight.js'
    updated = _adapt_box(text)
    initial = _replace(init.read_text(),
                       'const data = fetch("xref.json").then((data) => data.json());',
                       'const data = Promise.resolve({});')
    highlights = _adapt_highlight(highlight.read_text())
    compact = _compact_index(index.read_text())
    init.write_text(initial)
    highlight.write_text(highlights)
    index.write_text(compact)
    box.write_text(updated)
