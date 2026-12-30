"""Chapter progress and resume behavior without a browser or wall-clock timers."""
from pathlib import Path
import shutil
import subprocess
import unittest


ASSET = Path(__file__).resolve().parents[1] / 'docs/literate/clrs-progress.js'
HARNESS = r"""
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { runInNewContext } from 'node:vm';

const source = readFileSync(process.argv[2], 'utf8');
const chapter = 'https://example.test/book/CLRSLean/FourthEdition/Chapter_26/';
const records = new Map();
const fire = (node, type, extra = {}) =>
  node.dispatchEvent(Object.assign(new Event(type, {cancelable: true}), extra));

class Element extends EventTarget {
  style = {};
  attrs = {};
  setAttribute(name, value) { this.attrs[name] = value; }
  removeAttribute(name) { delete this.attrs[name]; }
  append(node) { this.child = node; }
}

function visit({url = chapter, history = 'navigate', blocked = false, height = 1000} = {}) {
  const location = new URL(url);
  const window = new EventTarget(), document = new EventTarget();
  window.localStorage = {
    getItem(key) {
      if (blocked) throw Error('Storage disabled');
      return records.get(key) ?? null;
    },
    setItem(key, value) {
      if (blocked) throw Error('Storage disabled');
      records.set(key, value);
    },
  };
  const reader = new Element(), title = new Element(), byline = new Element();
  const targets = [0, 1].map(i => ({
    getBoundingClientRect: () => ({top: 80 + 300 + i * height - reader.scrollTop})
  }));
  const links = targets.map((e, i) => Object.assign(new Element(), {
    hash: '#' + i, href: chapter + '#' + i, textContent: 'Section ' + i,
  }));
  const inline = links.map(l => Object.assign(new Element(), {hash: l.hash}));
  Object.assign(reader, {
    scrollHeight: 300 + 2 * height, clientHeight: 500, scrollTop: 0,
    getBoundingClientRect: () => ({top: 80}),
    querySelectorAll: () => inline, querySelector: () => byline,
    contains: node => targets.includes(node),
    focus(options) { assert.equal(options.preventScroll, true); }
  });
  document.querySelector = () => ({
    querySelector: selector => selector === '.title-bar' ? title : reader,
    querySelectorAll: () => links,
  });
  document.getElementById = id => targets[id];
  document.createElement = () => new Element();
  const timers = new Set(), frames = [];
  runInNewContext(source, {
    document, window, location,
    performance: {getEntriesByType: () => [{type: history}]},
    requestAnimationFrame(fn) { return frames.push(fn); },
    setTimeout(fn) { timers.add(fn); return fn; },
    clearTimeout(fn) { timers.delete(fn); }
  });
  const flush = () => frames.splice(0).forEach(fn => fn());
  const scroll = y => { reader.scrollTop = y; fire(reader, 'scroll'); };
  flush();
  return {reader, window, document, location, links, inline, bar: title.child, resume: byline.child,
          timers, frames, flush, scroll};
}
"""


@unittest.skipUnless(shutil.which('node'), 'Node is needed to test reader progress')
class ReaderProgressTests(unittest.TestCase):
    def run_js(self, code):
        subprocess.run(['node', '--input-type=module', '-', str(ASSET)],
                       input=HARNESS + code, text=True, check=True)

    def test_coalesced_tracking_and_storage_disabled(self):
        self.run_js("""
const page = visit({blocked: true});
page.scroll(300);
page.scroll(600);
assert.equal(page.frames.length, 1);
page.flush();
assert.equal(page.links[0].attrs['aria-current'], 'location');
assert.equal(page.inline[0].attrs['aria-current'], 'location');
assert.equal(page.bar.style.transform, 'scaleX(0.3333333333333333)');
page.scroll(1800);
page.flush();
assert.equal(page.links[0].attrs['aria-current'], undefined);
assert.equal(page.links[1].attrs['aria-current'], 'location');
assert.equal(page.bar.style.transform, 'scaleX(1)');
fire(page.window, 'pagehide');
assert.equal(records.size, 0);
""")

    def test_last_headings_can_share_the_same_scroll_position(self):
        self.run_js("""
const page = visit({height: 200});
page.scroll(200);
page.location.hash = '#0';
page.flush();
assert.equal(page.links[0].attrs['aria-current'], 'location');
page.location.hash = '#1';
fire(page.window, 'hashchange');
page.flush();
assert.equal(page.links[1].attrs['aria-current'], 'location');
""")

    def test_explicit_resume_after_immediate_exit_and_reflow(self):
        self.run_js("""
const page = visit();
page.scroll(500);
page.scroll(736);
assert.equal(records.size, 0);
assert.equal(page.timers.size, 1);
fire(page.window, 'pagehide');
assert.equal(page.timers.size, 0);
assert.equal(records.size, 1);
assert.deepEqual(JSON.parse([...records.values()][0]), [0, 0.5]);
const again = visit({height: 2000});
assert.equal(again.reader.scrollTop, 0);
assert.equal(again.resume.textContent, 'Resume reading');
assert.equal(again.resume.href, chapter + '#0');
assert.equal(fire(again.resume, 'click', {ctrlKey: true}), true);
assert.equal(again.reader.scrollTop, 0);
assert.equal(fire(again.resume, 'click'), false);
assert.equal(again.reader.scrollTop, 1236);
assert.equal(again.reader.tabIndex, -1);
""")

    def test_location_scope_bookmarks_history_and_invalid_records(self):
        self.run_js("""
const page = visit({url: chapter + '?terms=private#symbol'});
page.scroll(950);
fire(page.window, 'pagehide');
assert.equal(records.size, 0);
fire(page.window, 'wheel');
page.scroll(1360);
page.document.visibilityState = 'hidden';
fire(page.document, 'visibilitychange');
assert.equal(records.size, 1);
assert.ok(!JSON.stringify([...records]).includes('private'));
assert.ok(!JSON.stringify([...records]).includes('symbol'));
assert.ok(visit().resume);
for (const options of [
  {url: chapter + '#2'}, {url: chapter + '?terms=foo'}, {history: 'back_forward'},
  {url: chapter.replace('/book/', '/another-book/')}, {url: chapter.replace('26', '27')},
  {url: chapter + 'Section_26_1/'}
]) {
  const next = visit(options);
  assert.equal(next.resume, undefined);
  assert.equal(next.reader.scrollTop, 0);
}
for (const value of ['bad', '[0,null]', '[-1,0]', '[99,0]', '[1,2]', '[0,"0.1"]']) {
  records.set([...records.keys()][0], value);
  assert.equal(visit().resume, undefined);
}
""")


if __name__ == '__main__':
    unittest.main()
