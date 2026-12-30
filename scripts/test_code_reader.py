"""Exercise Lean reader actions with a minimal DOM and a simulated clipboard."""
from pathlib import Path
import shutil
import subprocess
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / 'docs/literate/clrs-code-reader.js'
HARNESS = r"""
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { runInNewContext } from 'node:vm';

const source = readFileSync(process.argv[2], 'utf8');

function reader({target, declaration, denied} = {}) {
  const location = new URL("https://example.test/book/Chapter_09/?terms=pivot#selected");
  const state = {};
  const dialog = new EventTarget();
  const controls = {};
  const element = () => ({
    style: {}, dataset: {},
    classList: {toggle() { return this.value = !this.value; }},
    setAttribute(key, value) { this[key] = value; },
    remove() { this.removed = true; },
    querySelector() { return null; },
    replaceChildren(label, node) { this.field = node; },
    focus() {}, select() { this.selected = true; },
    append(text) { this.textContent = (this.textContent || '') + text; this.lastChild = {textContent:text}; },
  });
  const box = {
    querySelector(selector) { return selector.includes(':target') ? target : declaration; },
    querySelectorAll() {
      return ['namespace Test', 'def a := 0\n', 'end Test'].map(text => ({
        cloneNode() { return {childNodes:[text], querySelectorAll() { return []; }}; },
      }));
    },
    append(button) { this.button = button; },
  };
  Object.assign(dialog, element(), {
    querySelector(selector) {
      const key = selector.match(/data-action="(\w+)"/)?.[1] || selector;
      return controls[key] ??= element();
    },
    showModal() { this.open = true; },
    close() { this.open = false; this.dispatchEvent(new Event('close')); },
  });
  const document = {
    body: {append(node) { assert.equal(node, dialog); }},
    querySelectorAll() { return [box]; },
    createElement(tag) {
      if (tag === 'dialog') return dialog;
      if (tag === 'textarea') return element();
      return {...element(), cloneNode() { return {...this, closest: () => box}; }};
    },
    addEventListener(type, fn) { this[type] = fn; },
    dispatchEvent(event) { this.event = event; },
  };
  const clipboard = {async writeText(value) {
    if (denied) throw new Error('Permission denied');
    state.value = value;
  }};
  runInNewContext(source, {
    window: {HTMLDialogElement: {prototype: dialog}}, document, location, URL,
    navigator: {clipboard}, CustomEvent: class {
      constructor(type, {detail}) { this.type = type; this.detail = detail; }
    },
  });
  assert.equal(box.button.textContent, undefined);
  assert.equal(box.button['aria-haspopup'], 'dialog');
  document.click({target: {closest: () => box.button}});
  assert.equal(document.event.type, 'clrs:code-open');
  assert.equal(document.event.detail.box, box);
  assert.equal(document.event.detail.dialog, dialog);
  assert.equal(document.event.detail.footer, controls.footer);
  assert.equal(dialog.open, true);
  return {state, dialog, controls, location};
}
"""


@unittest.skipUnless(shutil.which('node'), 'Node is needed to evaluate the reader asset')
class CodeReaderTests(unittest.TestCase):
    def run_js(self, source):
        subprocess.run(['node', '--input-type=module', '-', str(SCRIPT)],
                       input=HARNESS + source, text=True, check=True)

    def test_link_prefers_target_then_real_declaration(self):
        self.run_js("""
const declaration = {id:'inline--a?', textContent:'a', dataset:{}};
const target = {id:'selected', textContent:'b', dataset:{binding:'const-Example.b'}};
const active = reader({target, declaration});
await active.controls.link.onclick();
assert.equal(active.state.value, 'https://example.test/book/Chapter_09/#selected');
assert.equal(active.controls.strong.textContent, 'Example.b');
const other = reader({declaration});
await other.controls.link.onclick();
assert.equal(other.state.value, 'https://example.test/book/Chapter_09/#inline--a%3F');
assert.ok(reader().controls.link.removed);
""")

    def test_copy_separates_commands_and_recovers_from_denial(self):
        self.run_js(r"""
const code = 'namespace Test\ndef a := 0\nend Test';
const allowed = reader();
await allowed.controls.copy.onclick();
assert.equal(allowed.state.value, code);
const blocked = reader({denied:true});
await blocked.controls.copy.onclick();
const field = blocked.controls['[role="status"]'].field;
assert.ok(field.readOnly && field.selected);
assert.equal(field.value, code);
""")

    def test_zoom_wrap_and_dismissal_are_local(self):
        self.run_js("""
const {controls, dialog} = reader();
controls.wrap.onclick({currentTarget:controls.wrap});
assert.equal(controls.wrap['aria-pressed'], 'false');
controls.wrap.onclick({currentTarget:controls.wrap});
assert.equal(controls.wrap['aria-pressed'], 'true');
for (let i=0; i<10; i++) controls.larger.onclick();
assert.equal(controls.pre.style.fontSize, '2rem');
assert.equal(controls.larger.disabled, true);
for (let i=0; i<12; i++) controls.smaller.onclick();
assert.equal(controls.pre.style.fontSize, '0.8rem');
assert.equal(controls.smaller.disabled, true);
controls.close.onclick();
assert.ok(dialog.removed);
""")


if __name__ == '__main__':
    unittest.main()
