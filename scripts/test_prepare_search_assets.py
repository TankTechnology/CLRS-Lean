"""Regression tests for the reader's lazy semantic and full-text search."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.prepare_search_assets import (
    SEARCH_STYLES, _adapt_highlight, _compact_index, _write_index, _write_names,
    combine_search_styles, search_stylesheet,
)

LITERATE = ROOT / 'docs/literate'


def index_script(data):
    return 'const __verso_searchIndexData = ' + json.dumps(data) + ''';
window.searchIndex = elasticlunr.Index.load(__verso_searchIndexData);
window.searchIndexVersion = "test";
'''


def run_js(source, cwd=None):
    subprocess.run(['node', '--input-type=module'], input=source, cwd=cwd,
                   text=True, check=True, timeout=20)


class SearchAssetTests(unittest.TestCase):
    def setUp(self):
        self.refs = [f"/CLRSLean/Foo's/#μ{i}" for i in range(12)]
        self.postings = {ref: {'tf': i} for i, ref in enumerate(reversed(self.refs))}
        self.data = {
            'documentStore': {
                'docInfo': {ref: {'contents': i} for i, ref in enumerate(self.refs)},
                'docs': {ref: {} for ref in self.refs},
                'length': str(len(self.refs)),
            },
            'index': {'contents': {'root': {'a': {'docs': self.postings, 'df': 12}}}},
            'pipeline': ['trimmer', 'stopWordFilter', 'stemmer'],
        }

        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.site = Path(work.name)
        self.folder = self.site / '-verso-search'
        self.folder.mkdir()
        self.domains = {
            'VersoHtml.constant': {'contents': {
                'private.key': [{'address': '/shared/', 'data': {'userName': 'X.δ'}, 'id': 'private___42'}],
                'other.key': [{'address': '/shared/', 'data': {'userName': 'X.y'}, 'id': 'X___y'}],
            }},
            'VersoHtml.module': {'contents': {'X.δ': [{'address': '/module/', 'id': 'X______'}]}},
        }
        (self.site / 'xref.json').write_text(json.dumps(self.domains))

    def test_search_styles_keep_order_and_partial_pages(self):
        links = []
        for name in SEARCH_STYLES:
            (self.folder / name).write_text(name)
            links.append(f'<link rel="stylesheet" href="-verso-search/{name}">')
        combine_search_styles(self.folder)
        self.assertEqual((self.folder / 'reader.css').read_text().splitlines(), list(SEARCH_STYLES))
        self.assertEqual(search_stylesheet(links[0]), links[0])
        doc = search_stylesheet(''.join(links))
        self.assertEqual(doc, '<link rel="stylesheet" href="-verso-search/reader.css">')
        self.assertEqual(doc, search_stylesheet(doc))

    def test_interning_preserves_posting_order_scores_and_original_links(self):
        data, refs, version = _compact_index(index_script(self.data))
        self.assertEqual(refs, self.refs)
        self.assertEqual(version, 'test')
        store = data['documentStore']
        docs = data['index']['contents']['root']['a']['docs']
        self.assertEqual(list(docs), [f'd{i}' for i in reversed(range(len(refs)))])
        for i, (key, posting) in enumerate(docs.items()):
            self.assertEqual(posting['tf'], i)
            self.assertIn(key, store['docs'])
            self.assertEqual(store['docInfo'][key]['contents'], 11 - i)

    def write_branches(self):
        # The namespace placeholder must retain its position between l.a and l.u.
        leaf = {'docs': {self.refs[0]: {'tf': 2}}, 'df': 1}
        self.data['index']['contents']['root']['c'] = {'l': {'a': leaf, 'r': {'s': leaf}, 'u': leaf}}
        self.data['index']['header'] = {'root': {'c': {'l': {'r': {'s': leaf}}}}}
        core, version = _write_index(self.folder, index_script(self.data))
        self.assertEqual(version, 'test')
        return core, json.loads((self.folder / core).read_text())

    def test_shards_keep_field_boundaries_and_order(self):
        _, core = self.write_branches()
        self.assertEqual(core['refs'], self.refs)
        self.assertEqual(core['index']['index']['contents']['root'], {})
        self.assertEqual(list(core['branches']), ['a', 'c', 'clr'])
        parts = {k: json.loads((self.folder / file).read_text())
                 for k, file in core['branches'].items()}
        self.assertEqual(list(parts['c']['contents']['l']), ['a', 'r', 'u'])
        self.assertIsNone(parts['c']['contents']['l']['r'])
        self.assertEqual(set(parts['clr']), {'contents', 'header'})
        self.assertEqual(parts['clr']['header']['s']['docs'], {'d0': {'tf': 2}})
        self.assertEqual(set(parts['a']), {'contents'})

    def test_names_deduplicate_paths_preserve_custom_ids_and_version_changes(self):
        names = _write_names(self.site)
        paths, groups, metadata = json.loads((self.folder / names).read_text())
        self.assertEqual(metadata, {'pages': {}, 'kinds': '--'})
        self.assertEqual(paths, ['/shared/', '/module/'])
        self.assertEqual(groups['VersoHtml.constant'], [['X.δ', 0, 'private___42'], ['X.y', 0]])
        self.assertEqual(groups['VersoHtml.module'], [['X.δ', 1]])
        self.assertEqual(names, _write_names(self.site))
        self.domains.pop('VersoHtml.module')
        (self.site / 'xref.json').write_text(json.dumps(self.domains))
        self.assertNotEqual(names, _write_names(self.site))
        (self.site / 'xref.json').write_text('{"unexpected": {}}')
        with self.assertRaisesRegex(ValueError, 'name domain'):
            _write_names(self.site)

    def test_category_index_uses_exact_routes_and_declaration_tokens(self):
        chapter = 'CLRSLean.FourthEdition.Chapter_33'
        section = chapter + '.Section_33_1_Clustering'
        route = '/' + section.replace('.', '/') + '/'
        modules = self.domains['VersoHtml.module']['contents']
        for module in (chapter, section, section + '.Rational', 'CLRSLean.Chapter_33'):
            modules[module] = [{'address': '/' + module.replace('.', '/') + '/', 'id': module}]
        modules['CLRSLean.FourthEdition.Chapter_32'] = [{'address': '/other/', 'id': 'x'}]
        constants = self.domains['VersoHtml.constant']['contents']
        for name in ('d', 't', 'unknown', 'mismatch', 'ambiguous'):
            constants[name] = [{'address': route, 'data': {'userName': name}, 'id': name}]

        def declaration(command, keyword, name, anchor):
            return (f'<span class="keyword token" data-binding="kw-occ-Lean.Parser.Command.{command}-12">'
                    f'{keyword}</span><span class="inter-text"> </span>'
                    f'<span class="const token" data-binding="const-{name}" id="{anchor}">{name}</span>')

        page = self.site / route.strip('/') / 'index.html'
        page.parent.mkdir(parents=True)
        page.write_text(declaration('definition', 'def', 'd', 'd') +
                        declaration('theorem', 'theorem', 't', 't') +
                        declaration('theorem', 'theorem', 'unknown', 'different') +
                        declaration('definition', 'def', 'other', 'mismatch') +
                        declaration('theorem', 'theorem', 'ambiguous', 'ambiguous') +
                        declaration('definition', 'def', 'ambiguous', 'ambiguous'))
        (self.site / 'xref.json').write_text(json.dumps(self.domains))
        paths, _, metadata = json.loads((self.folder / _write_names(self.site)).read_text())
        self.assertEqual(metadata['kinds'], '--dt---')
        self.assertEqual(metadata['pages'], {
            str(paths.index('/CLRSLean/FourthEdition/Chapter_33/')): [
                'chapter', 'Chapter 33. Machine-Learning Algorithms'],
            str(paths.index(route)): ['section', '33.1. Clustering'],
        })

    def test_malformed_assets_fail_during_build(self):
        for bad in ('', 'const __verso_searchIndexData = {', index_script({}),
                    index_script(dict(self.data, index={'contents': {}})),
                    index_script(dict(self.data, documentStore={'docs': []}))):
            with self.assertRaises(ValueError):
                _compact_index(bad)
        with self.assertRaisesRegex(ValueError, 'index version'):
            _compact_index(index_script(self.data).replace('"test"', '"../test"'))
        with self.assertRaisesRegex(ValueError, 'term initial'):
            _write_index(self.folder, index_script(dict(self.data, index={'x': {'root': {'abc': {}}}})))
        self.postings['unknown'] = {'tf': 1}
        with self.assertRaisesRegex(ValueError, 'Unknown Verso document'):
            _compact_index(index_script(self.data))

    @unittest.skipUnless(shutil.which('node'), 'Node is needed to evaluate emitted JavaScript')
    def test_highlighter_preserves_source_text_with_no_loaded_index(self):
        script = _adapt_highlight('''
const searchIndex = window
    .searchIndex;
    // Function to highlight text in a text node
    /** Function to traverse DOM */
document.querySelectorAll("main section").forEach(highlightTextNode);
''')
        run_js('''
import assert from 'node:assert/strict';
const window = {}, elasticlunr = () => ({pipeline: {}});
const expandHlMatches = true, searchTerms = {so: 'so', sort: 'sort"'};
const tokenizeText = text => [...text.matchAll(/[a-z]+/g)].map(([word]) => ({
    stem: word, original: word, start: text.indexOf(word), end: text.indexOf(word) + word.length
}));
let result;
const document = {
    createDocumentFragment: () => ({items: [], append(...args) { this.items.push(...args); }}),
    createElement: () => ({addEventListener() {}}),
    querySelectorAll: () => [
        {textContent: 'untouched'},
        {textContent: 'x < sorting & y', replaceWith: fragment => result = fragment}
    ]
};
''' + script + '''
assert.deepEqual(searchIndex.pipeline, {});
assert.equal(result.items[0], 'x < ');
assert.equal(result.items[1].textContent, 'sorting');
assert.equal(result.items[1].title, 'Result for “sort"”');
assert.equal(result.items[2], ' & y');
''')

    @unittest.skipUnless(shutil.which('node'), 'Node is needed to exercise worker search')
    def test_lazy_engine_shares_requests_restores_references_and_retries(self):
        core, _ = self.write_branches()
        names = _write_names(self.site)
        # Small stand-ins for Verso and Elasticlunr let the real engine run offline.
        (self.site / 'package.json').write_text('{"type": "module"}')
        shutil.copy2(LITERATE / 'clrs-search-engine.js', self.site)
        (self.folder / 'domain-mappers.js').write_text('export const searchPriorities = {};')
        (self.folder / 'search-box.js').write_text(
            f'export const clrsCore = "{core}", clrsNames = "{names}";' + '''
export function computeCandidates(query, {mappedData, searchIndex}) {
  const names = (mappedData['X.δ'] ?? []).map(searchable => ({
    kind: 'semantic', searchable,
    fuzzysortResult: {target: searchable.searchKey, highlight: mark => [mark('X'), '.δ']},
  }));
  const full = searchIndex?.search(query).map(textMatch => ({kind: 'fullText', textMatch})) ?? [];
  return [...names, ...full];
}
''')
        run_js('''
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {search} from './clrs-search-engine.js';
import {clrsCore as core, clrsNames as names} from './-verso-search/search-box.js';
const {branches, refs} = JSON.parse(readFileSync('-verso-search/' + core, 'utf8'));
const requests = [];
const fail = new Set([names, branches.a]);
globalThis.fetch = async url => {
  const file = url.pathname.split('/').pop();
  requests.push(file);
  return {ok: !fail.delete(file), json: () => JSON.parse(readFileSync(url, 'utf8'))};
};
globalThis.fuzzysort = {prepare: text => text};
globalThis.elasticlunr = {
  tokenizer: query => query.split('-'),
  Index: {load: ({index}) => ({
    index, pipeline: {run: terms => terms.map(t => t.toLowerCase())},
    search(query) {
      const root = index.contents.root;
      if (query === 'CL') {
        assert.deepEqual(Object.keys(root.c.l), ['a', 'r', 'u']);
        assert.equal(index.header.root.c.l.r.s.df, 1);
        return [{ref: 'd0', score: 2}];
      }
      return Object.keys(root.a?.docs ?? {}).map(ref => ({ref, score: 1}));
    }
  })},
};
assert.equal(requests.length, 0);
await assert.rejects(search({query: 'a'}));
const [first, second] = await Promise.all([search({query: 'a', limit: 3}), search({query: 'a'})]);
assert.equal(first.total, 14);
assert.equal(first.matches.length, 3);
assert.equal(first.matches[2].textMatch.ref, refs[11]);
assert.equal(second.matches.length, 14);
assert.deepEqual(first.matches.slice(0, 2).map(hit => hit.searchable.address),
                 ['/shared/#private___42', '/module/#X______']);
assert.deepEqual(first.matches[0].fuzzysortResult.parts, [{v: 'X'}, '.δ']);
assert.deepEqual(structuredClone(first), first);
assert.deepEqual(requests.sort(), [core, names, names, branches.a, branches.a].sort());
const page = {offset: 0, fullText: true, domains: ['VersoHtml.module']};
const partialPage = await search({query: 'a', limit: 3, page});
assert.deepEqual(partialPage.counts, {
  fullText: 12, domains: {'VersoHtml.constant': 1, 'VersoHtml.module': 1},
});
assert.equal(partialPage.total, 14);
assert.equal(partialPage.filtered, 13);
assert.equal(partialPage.matches[0].searchable.domainId, 'VersoHtml.module');
assert.equal(partialPage.matches[2].textMatch.ref, refs[10]);
page.offset = 3;
const next = await search({query: 'a', limit: 3, page});
assert.equal(next.matches[0].textMatch.ref, refs[9]);
page.offset = 0;
page.fullText = false;
const filtered = await search({query: 'a', limit: 3, page});
assert.equal(filtered.filtered, 1);
assert.equal(filtered.matches.length, 1);
assert.equal(requests.length, 5);
await search({query: 'clustering-a'});
assert.equal(requests.at(-1), branches.c);
assert.ok(!requests.includes(branches.clr));
fail.add(branches.clr);
const partial = await search({query: 'CL'});
assert.equal(partial.total, 2);
assert.match(partial.warning, /Full-text/);
const broad = await search({query: 'CL'});
assert.equal(broad.warning, '');
assert.equal(broad.matches[2].textMatch.ref, refs[0]);
await search({query: 'clrs'});
assert.equal(requests.filter(file => file === branches.clr).length, 2);
const fresh = await import('./clrs-search-engine.js?fresh');
fail.add(names);
const textOnly = await fresh.search({query: 'a'});
assert.match(textOnly.warning, /Name/);
assert.equal(textOnly.total, 12);
assert.equal((await fresh.search({query: 'a'})).total, 14);
// Early responses are consumed once. Failed ones can be loaded again.
const early = await import('./clrs-search-engine.js?early');
const before = requests.length;
early.prime(new Map([[core, Promise.resolve(null)], [names, Promise.resolve({
  ok: true, json: () => JSON.parse(readFileSync('-verso-search/' + names, 'utf8')),
})]]));
assert.match((await early.search({query: 'a'})).warning, /Full-text/);
assert.equal(requests.length, before);
assert.equal((await early.search({query: 'a'})).total, 14);
assert.deepEqual(requests.slice(before), [core, branches.a]);
''', cwd=self.site)

    @unittest.skipUnless(shutil.which('node'), 'Node is needed to exercise the worker bridge')
    def test_reader_categories_keep_ranking_and_route_book_titles_without_index_requests(self):
        (self.site / 'package.json').write_text('{"type": "module"}')
        shutil.copy2(LITERATE / 'clrs-search-engine.js', self.site)
        (self.folder / 'domain-mappers.js').write_text('export const searchPriorities = {};')
        (self.folder / 'search-box.js').write_text('''
export const clrsCore = 'core', clrsNames = 'names';
export function computeCandidates(query, {mappedData}) {
  const named = key => ({
    kind: 'semantic', searchable: mappedData[key][0],
    fuzzysortResult: {target: key, highlight: () => [key]},
  });
  const text = ref => ({kind: 'fullText', textMatch: {ref}});
  return [named('thm'), text('/a/#unknown'), named('def'), text('/a/#actual'), named('odd')];
}
''')
        run_js('''
import assert from 'node:assert/strict';
import {search} from './clrs-search-engine.js';
const requests = [];
const names = [
  ['/a/', '/ch3/', '/ch33/', '/sec/'],
  {'VersoHtml.constant': [['thm', 0, 'actual'], ['def', 0], ['odd', 0]],
   'VersoHtml.module': [['chapter3', 1], ['chapter33', 2], ['section', 3]]},
  {kinds: 'td-', pages: {
    1: ['chapter', 'Chapter 3. Growth'], 2: ['chapter', 'Chapter 33. Machine-Learning Algorithms'],
    3: ['section', '33.1. Clustering'],
  }}
];
globalThis.fetch = async url => {
  const file = url.pathname.split('/').pop();
  requests.push(file);
  return {ok: true, json: () => file === 'names' ? names : {index: {}, refs: [], branches: {}}};
};
globalThis.elasticlunr = {
  tokenizer: q => [q],
  Index: {load: () => ({search() {}, pipeline: {run: terms => terms}})},
};
globalThis.fuzzysort = {prepare: name => name};
const query = (category, query = 'x', options = {}) => search({query, limit: 1, page: {
  offset: 0, domains: ['VersoHtml.constant', 'VersoHtml.module'], fullText: true, category, ...options,
}});
assert.equal((await query('chapter', '3')).total, 1);
assert.equal((await query('chapter', '')).total, 2);
assert.equal((await query('chapter', '', {offset: 1})).matches[0].searchable.address, '/ch33/');
assert.equal((await query('chapter', 'Machine Learning')).matches[0].searchable.address, '/ch33/');
assert.equal((await query('section', '§33.1')).matches[0].searchable.searchKey, '33.1. Clustering');
assert.deepEqual(requests, ['names']);
assert.equal((await query('')).total, 5);
assert.equal((await query('theorem')).filtered, 2);
assert.equal((await query('theorem')).matches[0].searchable.searchKey, 'thm');
assert.equal((await query('theorem', 'x', {offset: 1})).matches[0].textMatch.ref, '/a/#actual');
assert.equal((await query('theorem', 'x', {fullText: false})).filtered, 1);
assert.equal((await query('definition')).filtered, 1);
assert.equal((await query('definition')).matches[0].searchable.searchKey, 'def');
assert.equal((await query('', 'x', {offset: 4})).matches[0].category, undefined);
assert.deepEqual(requests, ['names', 'core']);
''', cwd=self.site)

    @unittest.skipUnless(shutil.which('node'), 'Node is needed to exercise the worker bridge')
    def test_bridge_lazy_dispatch_out_of_order_replies_and_fallback(self):
        (self.site / 'package.json').write_text('{"type": "module"}')
        (self.site / 'clrs-search-engine.js').write_text('export const search = job => job.query;')
        shutil.copy2(LITERATE / 'clrs-search.js', self.site)
        run_js('''
import assert from 'node:assert/strict';
const src = new URL('./clrs-search.js', import.meta.url).href;
globalThis.document = {currentScript: {src}};
globalThis.window = {docPriorities: {x: 1}, clrsSearchFiles: ['names', 'core']};
const jobs = [];
let worker, terminated = false;
globalThis.Worker = class {
  constructor(url) { assert.equal(url, src); assert.equal(worker, undefined); worker = this; }
  postMessage(job) { jobs.push(job); }
  terminate() { terminated = true; }
};
await import(src);
assert.equal(worker, undefined);
const first = window.clrsSearch('first', 30);
const second = window.clrsSearch('second');
assert.equal(jobs[0].limit, 30);
assert.deepEqual(jobs[0].files, ['names', 'core']);
assert.equal(jobs[1].files, undefined);
assert.deepEqual(jobs[1].docPriorities, {x: 1});
assert.notEqual(jobs[0].id, jobs[1].id);
worker.onmessage({data: {id: jobs[1].id, result: 2}});
worker.onmessage({data: {id: jobs[0].id, result: 1}});
assert.deepEqual(await Promise.all([first, second]), [1, 2]);
const failure = window.clrsSearch('failed');
worker.onmessage({data: {id: jobs[2].id, failed: true}});
await assert.rejects(failure);
const queued = [window.clrsSearch('a'), window.clrsSearch('b')];
worker.onerror({preventDefault() {}});
assert.equal(terminated, true);
assert.deepEqual(await Promise.all(queued), ['a', 'b']);
assert.equal(await window.clrsSearch('local'), 'local');
assert.equal(jobs.length, 5);
globalThis.Worker = class { constructor() { throw new Error('Worker blocked'); } };
await import(src + '?blocked');
assert.equal(await window.clrsSearch('blocked'), 'blocked');
let expire;
globalThis.setTimeout = callback => { expire = callback; };
globalThis.Worker = class { postMessage() {} terminate() {} };
await import(src + '?silent');
const waiting = window.clrsSearch('timeout');
expire();
assert.equal(await waiting, 'timeout');
''', cwd=self.site)


if __name__ == '__main__':
    unittest.main()
