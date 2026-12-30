"""Test speculative chapter navigation without network access or wall-clock waits."""
from pathlib import Path
import shutil
import subprocess
import unittest


ASSET = Path(__file__).resolve().parents[1] / 'docs/literate/clrs-prefetch.js'
HARNESS = r"""
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { runInNewContext } from 'node:vm';

const source = readFileSync(process.argv[2], 'utf8');
const root = 'https://example.test/CLRS-Lean/CLRSLean/FourthEdition/';
const chapter = n => root + 'Chapter_' + String(n).padStart(2, '0') + '/';
const link = href => Object.assign(new EventTarget(), {href});
const fire = (element, type, pointerType = 'mouse') =>
    element.dispatchEvent(Object.assign(new Event(type), {pointerType}));

function visit({number = 9, path = chapter(number), href = chapter(number + 1),
                connection, narrow = false, reduced = false, online = true} = {}) {
  const next = link(href), prev = link(chapter(number - 1)), sidebar = link(href);
  const hints = [], idle = [], timers = new Set(), reader = {scrollTop: 0};
  const document = new EventTarget(), window = new EventTarget();
  const pager = {
    querySelector: query => query.includes('prev') ? prev : next,
    closest: () => reader,
  };
  document.querySelector = query => query.includes('pagination') ? pager : sidebar;
  document.visibilityState = 'visible';
  document.createElement = () => ({relList: {supports: rel => rel === 'prefetch'}});
  document.head = {append(hint) {
    assert.equal(hint.rel, 'prefetch');
    hint.isConnected = true;
    hints.push(hint.href);
  }};
  let intersect;
  window.IntersectionObserver = class {
    constructor(callback) { intersect = visible => callback([{isIntersecting: visible}]); }
    observe(element) { assert.equal(element, next); }
  };
  window.requestIdleCallback = callback => idle.push(callback);
  runInNewContext(source, {
    URL, location: new URL(path), document, window, navigator: {connection, onLine: online},
    matchMedia: q => ({matches: q.includes('reduced-data') ? reduced : !narrow}),
    IntersectionObserver: window.IntersectionObserver,
    setTimeout(callback) { timers.add(callback); return callback; },
    clearTimeout: callback => timers.delete(callback),
  });
  const tick = () => { for (const timer of timers) timer(); timers.clear(); };
  const flush = () => { tick(); idle.splice(0).forEach(callback => callback()); };
  return {next, prev, sidebar, hints, tick, flush, document, window, reader, intersect};
}
"""


@unittest.skipUnless(shutil.which('node'), 'Node is needed to evaluate the reader asset')
class ReaderPrefetchTests(unittest.TestCase):
    def run_js(self, code):
        subprocess.run(['node', '--input-type=module', '-', str(ASSET)],
                       input=HARNESS + code,
                       text=True, check=True)

    def test_intent_and_one_chapter_budget(self):
        self.run_js("""
const page = visit();
page.intersect(true);
page.flush();
fire(page.sidebar, 'pointerenter');
fire(page.sidebar, 'pointerleave');
fire(page.next, 'pointerenter', 'touch');
page.flush();
assert.deepEqual(page.hints, []);
page.reader.scrollTop = 800;
page.intersect(true);
page.tick();
assert.deepEqual(page.hints, []);
page.intersect(false);
page.flush();
assert.deepEqual(page.hints, []);
page.intersect(true);
page.flush();
fire(page.prev, 'focus');
page.flush();
assert.deepEqual(page.hints, [chapter(10)]);

const keyboard = visit();
fire(keyboard.prev, 'focus');
keyboard.flush();
assert.deepEqual(keyboard.hints, [chapter(8)]);
const mouse = visit();
fire(mouse.sidebar, 'pointerenter');
mouse.flush();
assert.deepEqual(mouse.hints, [chapter(10)]);
""")

    def test_recheck_visibility_connection_and_link_at_idle(self):
        self.run_js("""
for (const options of [
  {narrow:true}, {reduced:true}, {online:false}, {connection:{saveData:true}},
  {connection:{type:'cellular'}}, {connection:{downlink:0.5}}, {connection:{effectiveType:'3g'}},
]) {
  const page = visit(options);
  fire(page.next, 'focus');
  page.flush();
  assert.deepEqual(page.hints, []);
}
for (const reason of ['hide', 'navigate', 'blur', 'connection', 'href']) {
  const connection = {};
  const page = visit({connection});
  fire(page.next, 'focus');
  page.tick();
  if (reason === 'hide') page.document.visibilityState = 'hidden';
  if (reason === 'navigate') fire(page.window, 'pagehide');
  if (reason === 'blur') fire(page.next, 'blur');
  if (reason === 'connection') connection.saveData = true;
  if (reason === 'href') page.next.href = chapter(17);
  page.flush();
  assert.deepEqual(page.hints, []);
}
""")

    def test_only_canonical_neighbors_in_the_current_project(self):
        self.run_js("""
for (const options of [
  {number:35}, {path:chapter(9) + 'Section_09_1/'}, {href:chapter(12)},
  {href:chapter(10) + '#proof'}, {href:chapter(10) + '?q=anything'},
  {href:chapter(10).replace('/CLRS-Lean/', '/other/')},
  {href:chapter(10).replace('example.test', 'external.test')},
]) {
  const page = visit(options);
  fire(page.next, 'focus');
  fire(page.sidebar, 'pointerenter');
  page.flush();
  assert.deepEqual(page.hints, []);
}
const first = visit({number:1});
fire(first.prev, 'focus');
first.flush();
assert.deepEqual(first.hints, []);
""")


if __name__ == '__main__':
    unittest.main()
