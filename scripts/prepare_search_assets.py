"""Adapt the pinned Verso search component for lazy, responsive book search."""
import hashlib
import json
import re
import shutil
from pathlib import Path

from scripts.search_categories import search_categories

SEARCH_STYLES = ('search-box.css', 'search-page.css', 'search-highlight.css', 'domain-display.css')


def combine_search_styles(folder: Path) -> None:
    """Keep Verso's cascade and relative paths while saving three blocking requests."""
    styles = [folder / name for name in SEARCH_STYLES]
    (folder / 'reader.css').write_bytes(b'\n'.join(path.read_bytes() for path in styles))


def search_stylesheet(document: str) -> str:
    links = [f'<link rel="stylesheet" href="-verso-search/{name}">' for name in SEARCH_STYLES]
    if not all(link in document for link in links):
        return document
    for link in links[1:]:
        document = document.replace(link, '')
    return document.replace(links[0], '<link rel="stylesheet" href="-verso-search/reader.css">')


def _replace(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f'Verso search hook changed: {old!r}')
    return text.replace(old, new, 1)


def _compact_index(text: str) -> tuple[dict, list[str], str]:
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
    version = re.search(r'window\.searchIndexVersion = "([a-zA-Z0-9_-]+)";', text[end:])
    if not version:
        raise ValueError('Invalid Verso search index version')
    return data, refs, version[1]


def _write_index(folder: Path, text: str) -> tuple[str, str]:
    """Split by first character and isolate the unusually heavy CLRS namespace."""
    index, refs, version = _compact_index(text)
    parts = {}
    for field, tree in index['index'].items():
        root = tree['root']
        for char, branch in list(root.items()):
            if char in ('df', 'docs'):
                continue
            if len(char) != 1 or not char.isascii():
                raise ValueError(f'Unexpected Verso term initial: {char!r}')
            parts.setdefault(char, {})[field] = root.pop(char)
            if char == 'c' and 'r' in branch.get('l', {}):
                parts.setdefault('clr', {})[field] = branch['l']['r']
                # Replacing in place preserves dictionary order for tied prefix scores.
                branch['l']['r'] = None

    def write(name, value):
        filename = f'clrs-{name}.{version}.json'
        (folder / filename).write_text(json.dumps(value, separators=(',', ':')), encoding='utf-8')
        return filename

    branches = {prefix: write(prefix.encode().hex(), parts[prefix])
                for prefix in sorted(parts, key=len)}
    core = write('core', dict(index=index, refs=refs, branches=branches))
    return core, version


def _write_names(site: Path) -> str:
    """Encode exactly the names and destinations used by Verso's two domain mappers."""
    domains = json.loads((site / 'xref.json').read_bytes())
    paths: dict[str, int] = {}
    groups = {}
    for domain, data in domains.items():
        if domain not in ('VersoHtml.constant', 'VersoHtml.module'):
            raise ValueError(f'Unexpected Verso name domain: {domain}')
        rows = groups[domain] = []
        for name, items in data['contents'].items():
            entry = items[0]
            key = name if domain == 'VersoHtml.module' else entry['data']['userName']
            row = [key, paths.setdefault(entry['address'], len(paths))]
            # Keep actual IDs for private declarations, Unicode and nonstandard anchors.
            if entry['id'] != re.sub('[^A-Za-z0-9_]', '___', key):
                row.append(entry['id'])
            rows.append(row)
    categories = search_categories(site, domains, paths)
    encoded = json.dumps([list(paths), groups, categories], separators=(',', ':')).encode()
    filename = f'clrs-names.{hashlib.sha256(encoded).hexdigest()[:16]}.json'
    (site / '-verso-search' / filename).write_bytes(encoded)
    return filename


def _span(text, start, end, replacement):
    """Replace a pinned Verso region, rejecting missing or ambiguous markers."""
    if text.count(start) != 1 or text.count(end) != 1:
        raise ValueError(f'Unexpected Verso search region: {start!r} to {end!r}')
    offset = text.index(start)
    return text[:offset] + replacement + text[text.index(end, offset):]


def _adapt_snippets(text: str) -> str:
    """Match the index tokenizer and keep valid hits without a visible match."""
    text = _replace(text, r'const regex = /\S+/g;', r'const regex = /[^\s-]+/g;')
    text = _replace(text, 'searchIndex.pipeline.run([match[0]])',
                    'searchIndex.pipeline.run([match[0].toLowerCase()])')
    text = _replace(text, r'            .split(/\s+/)', r'            .split(/[\s-]+/)')
    text = _replace(text, '    let inHeader = true;\n', '')
    text = _replace(text, '        inHeader = false;\n', '')
    # Valid indexed terms can cross markup boundaries. Reserve null for a
    # missing document so the standalone page only offers retries on failure.
    return _span(text, '    if (!contentHl) {', '    searchTerm.append(contentHl);', r'''
    if (!contentHl) {
        const excerpt = doc.contents.trim().replace(/\s+/g, " ");
        const length = Math.max(60, contentContext * 2);
        contentHl = document.createElement("span");
        contentHl.textContent = excerpt.slice(0, length) + (excerpt.length > length ? "…" : "");
    }
''')


def _adapt_box(text: str, core: str, version: str, names: str) -> str:
    text = _adapt_snippets(text)
    # The pure scoring exports must also import in a worker, without a DOM.
    text = _span(text, '// Hacky way to import the fuzzysort library', '/**\n * @typedef {{id:', f'''
export const clrsCore = "{core}";
export const clrsNames = "{names}";
if (typeof window !== 'undefined') window.clrsSearchFiles = [clrsNames, clrsCore];
const fuzzysort = globalThis.fuzzysort;
const searchIndex = elasticlunr();

''')
    text = _replace(text, '})(window);', '})(globalThis);')
    text = _span(text, '    // `window.searchIndexVersion`', '    script.src =',
                 f'    const version = "{version}";\n')
    text = _replace(text, 'fuzzysortResult\n                .highlight((v) => ({ v }))', 'fuzzysortResult.parts')
    # Verso already prefills the text. setValue also steals focus from the target.
    text = _replace(text, 'this.setValue(query);', 'this.filter = query;')
    needle = 'this.comboboxNode.addEventListener("keyup", this.onComboboxKeyUp.bind(this));'
    text = _replace(text, needle, needle + '''
        this.comboboxNode.addEventListener("input", this.onComboboxKeyUp.bind(this));''')
    text = _span(text, '    onComboboxClick() {', '    async onComboboxFocus() {', '''
    onComboboxClick() {
        if (this.isClosed() && this.comboboxNode.textContent.trim()) this.onComboboxFocus();
    }

''')
    text = _replace(text, 'onComboboxBlur() {', '''onComboboxBlur() {
        this.requestCounter++;
        setTimeout(() => {
            if (document.activeElement !== this.comboboxNode) this.close(false);
        }, 100);''')
    # An outside click can be followed immediately by focusing search. Never
    # let the old delayed close hide the new query during its debounce period.
    text = _replace(text, 'setTimeout(this.close.bind(this, true), 100);', '''
            const request = ++this.requestCounter;
            setTimeout(() => {
                if (request === this.requestCounter) this.close(true);
            }, 100);''')
    text = _replace(text, 'case "Escape":', 'case "Escape":\n                this.requestCounter++;')
    text = _replace(text, '                    await this.filterOptions();', '')
    text = _replace(text, 'await this.filterOptions();\n        this.setVisualFocusCombobox();',
                    '''this.setVisualFocusCombobox();
        const pending = this.filterOptions();
        const request = this.requestCounter;
        await pending;
        if (request !== this.requestCounter || document.activeElement !== this.comboboxNode) return;''')
    text = _replace(text, 'const option = await this.filterOptions();', '''const pending = this.filterOptions();
                    const request = this.requestCounter;
                    const option = await pending;
                    if (request !== this.requestCounter || document.activeElement !== this.comboboxNode) return;''')
    # Invalidate old results before waiting for the worker or snippet files.
    text = _span(text, '        const currentOptionText = opt(this.currentOption, resultToText);',
                 '        const /** @type {HTMLLIElement[]} */ listboxResults', '''        const requestCount = ++this.requestCounter;
        const filter = this.filter;
        this.filteredOptions = [];
        this.currentOption = this.firstOption = this.lastOption = null;
        this.listboxNode.replaceChildren();
        this.close(true);
        if (!filter.trim()) return null;

        const note = document.createElement("li");
        note.setAttribute("role", "status");
        note.textContent = "Searching…";
        this.listboxNode.append(note);
        this.open();
        await new Promise(resolve => setTimeout(resolve, 120));
        if (this.requestCounter !== requestCount) return null;
        let response;
        try {
            response = await window.clrsSearch(filter, 30);
        } catch {
            note.textContent = "Search unavailable. Type to retry.";
            return null;
        }
        if (this.requestCounter !== requestCount) return null;
        const {matches: shownCandidates, total: totalCandidates, warning} = response;
        const allResults = document.createElement("a");
        allResults.href = this.searchPagePath + "?q=" + encodeURIComponent(filter.trim());
        allResults.textContent = "All results and filters";
        allResults.className = "clrs-all-results";
        if (!totalCandidates) {
            note.textContent = warning || "No results";
            if (this.searchPagePath) note.append(" · ", allResults);
            return null;
        }
        for (const hit of shownCandidates) {
            if (hit.kind === "fullText") loadBucket(hit.textMatch.ref);
        }

''')
    text = _replace(text, 'let /** @type {SearchResult|null} */ newCurrentOption = null;', '')
    text = _replace(text, '''            if (currentOptionText === resultToText(searchResult) && !newCurrentOption) {
                newCurrentOption = searchResult;
            }''', '')
    text = _replace(text, '''        if (newCurrentOption) {
            this.currentOption = newCurrentOption;
        }''', '')
    text = _replace(text, 'return newCurrentOption ?? this.firstOption;', 'return this.firstOption;')
    text = _replace(text, 'listboxResults.push(moreResults);', '''if (warning) moreResults.textContent += " · " + warning;
        if (filteredOptions.length < shownCandidates.length) {
            moreResults.textContent += " · Some results could not load. Type to retry.";
        }
        if (this.searchPagePath) moreResults.append(" · ", allResults);
        listboxResults.push(moreResults);''')
    # The sticky search-page link can wrap on phones. Verso's manual scroll
    # calculation must reserve its actual height when arrowing through hits.
    text = _replace(text, 'this.listboxNode.scrollTop + this.listboxNode.offsetHeight <',
                    'this.listboxNode.scrollTop + visibleHeight <')
    text = _replace(text, 'el.offsetTop + el.offsetHeight - this.listboxNode.offsetHeight;',
                    'el.offsetTop + el.offsetHeight - visibleHeight;')
    text = _replace(text, 'el.setAttribute("aria-selected", "true");', '''
                el.setAttribute("aria-selected", "true");
                const footer = this.listboxNode.querySelector(".more-results");
                const visibleHeight = this.listboxNode.clientHeight - (footer?.offsetHeight ?? 0);''')
    text = _replace(text, 'const candidate = shownCandidates[i];',
                    'if (requestCount !== this.requestCounter) return null;\n            const candidate = shownCandidates[i];')
    text = _replace(text, 'if (!option) continue;', '''if (!option) continue;
            option.id = this.listboxNode.id + "-option-" + i;''')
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


def _keep_search_anchor(text: str) -> str:
    """Let the browser place the fragment once. Only user actions scroll to hits."""
    text = _replace(text, r'/[^\s(),."“”—:]+/g', r'/[^\s(),."“”—:-]+/g')
    text = _replace(text, r'const regex = /\S+/g;', r'const regex = /[^\s-]+/g;')
    if text.count('searchIndex.pipeline.run([match[0]])') != 2:
        raise ValueError('Verso highlight tokenizer changed')
    text = text.replace('searchIndex.pipeline.run([match[0]])',
                        'searchIndex.pipeline.run([match[0].toLowerCase()])')
    text = _span(text, '/** Scroll to first highlight after a specific element',
                 '/** Checks whether there', '')
    text = _replace(text, 'const currentCount = document.createElement("span");',
                    'const currentCount = document.createElement("button");')
    text = _replace(text, 'currentCount.title = "";',
                    'currentCount.title = hasHighlights ? "Go to first match" : "No matches";')
    text = _replace(text, 'nextBtn.disabled = !hasHighlights;',
                    'nextBtn.disabled = currentCount.disabled = !hasHighlights;')
    text = _replace(text, '() => scrollToHighlight(currentHighlightIndex)',
                    '() => { if (currentHighlightIndex < 0) nextHighlight(); else scrollToHighlight(currentHighlightIndex); }')
    text = _replace(text, 'behavior: "smooth",',
                    'behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "instant" : "smooth",')
    # Pinned Verso has two initializers, both scheduling a second scroll 100 ms
    # after the browser places :target. Keep selection separate from navigation.
    marker = '// Run the highlighter when DOM is ready'
    if text.count(marker) != 1 or text.count('scrollToFirstHighlightAfter(elementId);') != 2:
        raise ValueError('Verso highlight initialization changed')
    return text[:text.index(marker)] + '''
function initializeHighlights() {
    if (!hasSearchQuery()) return;
    highlightSearchTerms();
    createControlButtons();
    // :target may not be set until after DOMContentLoaded. A declaration's
    // prose usually precedes its anchor, so prefer matches in that paragraph.
    let target;
    try { target = document.getElementById(decodeURIComponent(location.hash.slice(1))); }
    catch { /* A malformed fragment need not disable search. */ }
    const intro = target?.closest(".code-box")?.previousElementSibling;
    const available = mark => !mark.closest("details:not([open])");
    let first = intro?.matches(".mod-doc") &&
        allHighlights.find(mark => intro.contains(mark) && available(mark));
    first ||= target && allHighlights.find(mark => available(mark) &&
        (target.compareDocumentPosition(mark) & Node.DOCUMENT_POSITION_FOLLOWING));
    currentHighlightIndex = allHighlights.indexOf(first || allHighlights.find(available));
    updateNavigationState();
}
if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", initializeHighlights, {once: true});
} else {
    initializeHighlights();
}
'''


def _adapt_page(text: str) -> str:
    # Reuse Verso's input, URL handling, filters and accessible count region.
    text = _span(text, 'import { domainMappers, searchPriorities }', '/** Cached references', '''
import {domainMappers} from "./domain-mappers.js";
import {createResultList} from "../clrs-search-page.js";

''')
    text = _span(text, '/**\n * Replace the results list', '/**\n * Update the URL', '''
const results = createResultList({
    filters, setCount,
    updateFilters: counts => counts ? updateFilterDisabled(counts) : clearFilterDisabled(),
});
const renderResultsFor = query => results.render(query, listEl);

''')
    text = _replace(text, 'await renderResultsFor(initialQuery);', 'void renderResultsFor(initialQuery);')
    return _replace(text, 'const q = input.value.trim();', 'results.cancel();\n        const q = input.value.trim();')


def prepare_search_assets(site: Path) -> None:
    folder = site / '-verso-search'
    box = folder / 'search-box.js'
    if not box.is_file():
        return
    text = box.read_text()
    if 'export const clrsCore =' in text:
        return
    init = folder / 'search-init.js'
    index = folder / 'searchIndex.js'
    highlight = folder / 'search-highlight.js'
    page = folder / 'search-page.js'
    combine_search_styles(folder)
    core, version = _write_index(folder, index.read_text())
    updated = _adapt_box(text, core, version, _write_names(site))
    initial = _replace(init.read_text(),
                       'const data = fetch("xref.json").then((data) => data.json());',
                       'const data = Promise.resolve({});')
    initial = _replace(initial, '${window.searchIndex ? "Search..." : "Jump to..."}', 'Search…')
    highlights = _keep_search_anchor(_adapt_highlight(highlight.read_text()))
    standalone = _adapt_page(page.read_text())
    init.write_text(initial)
    highlight.write_text(highlights)
    page.write_text(standalone)
    box.write_text(updated)
    for script in ('clrs-search-engine.js', 'clrs-search-page.js'):
        shutil.copy2(Path(__file__).resolve().parents[1] / 'docs/literate' / script, site)
    # The generated HTML now points both search interfaces to the worker bridge.
    index.unlink()
