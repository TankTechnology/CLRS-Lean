"""Regression tests for the reader's lazy semantic and full-text search."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.prepare_search_assets import _adapt_highlight, _compact_index


def index_script(data):
    return 'const __verso_searchIndexData = ' + json.dumps(data) + ''';
window.searchIndex = elasticlunr.Index.load(__verso_searchIndexData);
window.searchIndexVersion = "test";
'''


def run_js(source):
    subprocess.run(['node', '--input-type=module'], input=source, text=True, check=True)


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

    @unittest.skipUnless(shutil.which('node'), 'Node is needed to evaluate emitted JavaScript')
    def test_interning_preserves_order_scores_and_original_links(self):
        script = _compact_index(index_script(self.data))
        self.assertEqual(script.count('/CLRSLean/'), len(self.refs))
        run_js('''
import assert from 'node:assert/strict';
const window = {};
const elasticlunr = { Index: { load: data => ({
  search(query, config) {
    assert.equal(query, 'a');
    assert.equal(config.expand, true);
    return Object.entries(data.index.contents.root.a.docs).map(([ref, entry]) => {
      assert.ok(data.documentStore.docs[ref]);
      assert.equal(data.documentStore.docInfo[ref].contents, 11 - entry.tf);
      return {ref, score: entry.tf};
    });
  }
}) } };
''' + script + '''
assert.equal(window.searchIndexVersion, 'test');
assert.deepEqual(window.searchIndex.search('a', {expand: true}),
    ''' + json.dumps([{'ref': ref, 'score': i} for i, ref in enumerate(self.postings)]) + ');')

    def test_malformed_assets_fail_during_build(self):
        for bad in ('', 'const __verso_searchIndexData = {', index_script({}),
                    index_script(dict(self.data, index={'contents': {}})),
                    index_script(dict(self.data, documentStore={'docs': []}))):
            with self.assertRaises(ValueError):
                _compact_index(bad)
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

    @unittest.skipUnless(shutil.which('node'), 'Node is needed to exercise input events')
    def test_loading_on_demand_retries_and_stale_input(self):
        loader = (ROOT / 'docs/literate/clrs-search.js').read_text()
        run_js('''
import assert from 'node:assert/strict';
const window = {}, scripts = [], refreshes = [], box = new EventTarget();
const document = {
  baseURI: 'https://example.test/book/', activeElement: box,
  createElement: () => ({remove() {}, setAttribute() {}}),
  head: {append: script => scripts.push(script)}
};
box.textContent = '';
box.parentElement = {append() {}};
let request, fetches = 0, timer, names = false, text = false;
const fetch = url => {
  assert.equal(url.href, 'https://example.test/book/xref.json');
  fetches++;
  return new Promise(resolve => { request = resolve; });
};
const setTimeout = callback => timer = callback;
const clearTimeout = () => timer = undefined;
const emit = type => box.dispatchEvent(new Event(type));
''' + loader + '''
window.clrsAttachSearch(box, () => names = true, () => text = true,
    () => refreshes.push([box.textContent, names, text]));
assert.equal(fetches, 0);
emit('focus');
emit('input');
assert.equal(fetches, 1);
assert.equal(timer, undefined);
assert.equal(scripts.length, 0);
box.textContent = 'pasted';
emit('input');
box.textContent = 'latest';
emit('input');
assert.equal(fetches, 1);
timer();
assert.equal(scripts[0].src, 'https://example.test/book/-verso-search/searchIndex.js');
request({ok: true, json: () => ({})});
await new Promise(setImmediate);
assert.deepEqual(refreshes, [['latest', true, false]]);
scripts[0].onerror();
emit('input');
box.dispatchEvent(Object.assign(new Event('keydown'), {key: 'Escape'}));
assert.equal(timer, undefined);
emit('input');
timer();
emit('blur');
window.searchIndex = {};
scripts[1].onload();
assert.equal(text, true);
assert.equal(refreshes.length, 1);
assert.equal(fetches, 1);
''')


if __name__ == '__main__':
    unittest.main()
