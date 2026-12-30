#!/usr/bin/env python3
"""Tests for the CLRS-Lean generated HTML optimizer."""

from __future__ import annotations

import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT_PATH = Path(__file__).with_name("optimize_literate_html.py")
SPEC = importlib.util.spec_from_file_location("optimize_literate_html", SCRIPT_PATH)
assert SPEC is not None
optimizer = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
sys.modules[SPEC.name] = optimizer
SPEC.loader.exec_module(optimizer)


class OptimizeLiterateHtmlTests(unittest.TestCase):
    def test_plain_lean_reserves_its_preformatted_line_count(self) -> None:
        start = '<div class="code-box">'
        source = (
            start + '\n  <code class="hl lean block" data-lean-context="lean">'
            '<span id="proof">def</span> x := <a href="a/#b">f</a>\n  y\n</code>'
            '<code class="hl lean block">\n#check &lt;foo&gt;&#10;bar</code></div>'
        )
        expected = source.replace(start, '<div class="code-box" style="--clrs-lines:5">')
        actual = optimizer.reserve_code_heights(source)
        self.assertEqual(expected, actual)
        self.assertEqual(actual, optimizer.reserve_code_heights(actual))

    def test_unpredictable_box_layouts_keep_native_rendering(self) -> None:
        code = '<code class="hl lean block">def x := 1</code>'
        for body in (
            code + '<pre class="lean-output">1</pre>',
            '<div class="md-text">Prose</div>' + code,
            '<code class="hl lean block"><span class="has-info warning">x</span></code>',
            '<code class="hl lean block">a<br>b</code>',
            '<code class="hl lean inline">x</code>',
            '<code class="hl lean block"></code>',
        ):
            with self.subTest(body=body):
                box = f'<div class="code-box">{body}</div>'
                self.assertEqual(box, optimizer.reserve_code_heights(box))

    def test_converts_marked_progress_matrix_to_semantic_table_once(self) -> None:
        self.assertTrue(
            hasattr(optimizer, "replace_progress_matrix"),
            "optimizer must expose the Progress matrix transform",
        )
        source = (
            '<section><h2 id="Chapter-Matrix">Chapter Matrix</h2>'
            "<pre>CLRS-PROGRESS-MATRIX\n"
            "Ch\tChapter\tStatus\tSections\tTracked\tGap units\n"
            "34\t34. NP-Completeness\tmain-proof-complete\t34.1;34.2\t49\t0"
            "</pre></section>"
        )

        first, first_changes = optimizer.replace_progress_matrix(source)
        second, second_changes = optimizer.replace_progress_matrix(first)

        self.assertEqual(1, first_changes)
        self.assertEqual(0, second_changes)
        self.assertEqual(first, second)
        self.assertIn('<table class="clrs-progress-matrix">', first)
        self.assertIn('<th scope="col">Chapter</th>', first)
        self.assertIn('<td data-label="Status">main-proof-complete</td>', first)
        self.assertNotIn("CLRS-PROGRESS-MATRIX", first)

    def test_canonical_link_injection_replaces_stale_link_idempotently(self) -> None:
        self.assertTrue(
            hasattr(optimizer, "inject_canonical_link"),
            "optimizer must expose canonical-link normalization",
        )
        source = (
            '<html><head><link rel="canonical" href="https://old.example/page">'
            "<title>CLRS-Lean</title></head><body></body></html>"
        )
        expected_url = "https://example.test/CLRS-Lean/CLRSLean/Progress/"

        first, first_changes = optimizer.inject_canonical_link(source, expected_url)
        second, second_changes = optimizer.inject_canonical_link(first, expected_url)

        self.assertEqual(1, first_changes)
        self.assertEqual(0, second_changes)
        self.assertEqual(first, second)
        self.assertEqual(1, first.count('rel="canonical"'))
        self.assertIn(f'href="{expected_url}"', first)
        self.assertNotIn("old.example", first)

    def test_injects_google_site_verification_meta_once(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp) / "index.html"
            page.write_text(
                """<!doctype html>
<html>
  <head><title>CLRS-Lean</title></head>
  <body><main>CLRS-Lean</main></body>
</html>
""",
                encoding="utf-8",
            )

            first = optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            first_text = page.read_text(encoding="utf-8")
            second = optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            second_text = page.read_text(encoding="utf-8")

        self.assertTrue(first.changed)
        self.assertEqual(first.injected_verification_meta, 1)
        self.assertFalse(second.changed)
        self.assertEqual(second.injected_verification_meta, 0)
        self.assertEqual(first_text, second_text)
        self.assertEqual(first_text.count("google-site-verification"), 1)
        self.assertIn(
            '<meta name="google-site-verification" '
            'content="_r82oikN7_rmuMq-yxTixWGiNVPoxC-OJcNLDlO1Atk" />',
            first_text,
        )
        self.assertLess(
            first_text.index("google-site-verification"),
            first_text.index("</head>"),
        )

    def test_injects_shared_reader_script_without_deferred_navigation_layout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp) / "index.html"
            page.write_text(
                """<!doctype html>
<html>
  <head><title>CLRS-Lean</title></head>
  <body>
    <aside class="sidebar">
      <nav class="module-tree">
        <details><summary><a href="CLRSLean/Chapter_02/">Chapter 2</a></summary>
          <div class="leaf"><a href="CLRSLean/Chapter_02/Section_02_1/">2.1</a></div>
        </details>
      </nav>
    </aside>
  </body>
</html>
""",
                encoding="utf-8",
            )

            stats = optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            text = page.read_text(encoding="utf-8")

        self.assertTrue(stats.changed)
        self.assertIn("<details>", text)
        self.assertNotIn("<details open>", text)
        self.assertIn("id=\"clrs-nav-state-script\"", text)
        self.assertNotIn("clrs-nav-bootstrap-script", text)
        self.assertNotIn("clrs-nav-pending", text)
        self.assertNotIn("localStorage", text)
        self.assertIn('src="clrs-reader.js"', text)

    def test_nav_script_keeps_summary_link_clicks_from_toggling(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp) / "index.html"
            page.write_text(
                """<!doctype html>
<html>
  <body>
    <nav class="module-tree">
      <details><summary><a href="CLRSLean/Chapter_16/" title="CLRSLean.Chapter_16">Chapter 16</a></summary></details>
    </nav>
  </body>
</html>
""",
                encoding="utf-8",
            )

            optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            text = page.read_text(encoding="utf-8")

        script = (SCRIPT_PATH.parents[1] / "docs/literate/clrs-reader.js").read_text()
        self.assertIn(".module-tree summary a", script)
        self.assertIn("event.stopPropagation()", script)

    def test_nav_state_injection_is_idempotent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp) / "index.html"
            page.write_text(
                """<!doctype html>
<html>
  <body>
    <nav class="module-tree">
      <details><summary><a href="CLRSLean/Chapter_02/">Chapter 2</a></summary></details>
    </nav>
  </body>
</html>
""",
                encoding="utf-8",
            )

            first = optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            first_text = page.read_text(encoding="utf-8")
            second = optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            second_text = page.read_text(encoding="utf-8")

        self.assertTrue(first.changed)
        self.assertFalse(second.changed)
        self.assertEqual(second.removed_nav_modules, 0)
        self.assertEqual(second.flattened_nav_details, 0)
        self.assertEqual(first_text, second_text)
        self.assertEqual(second_text.count("clrs-nav-state-script"), 1)

    def test_nav_state_script_replaces_stale_version(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp) / "index.html"
            page.write_text(
                """<!doctype html>
<html>
  <body>
    <nav class="module-tree">
      <details><summary><a href="CLRSLean/Chapter_02/">Chapter 2</a></summary></details>
    </nav>
    <script id="clrs-nav-state-script">const oldKey = "clrs.nav.state.v4";</script>
  </body>
</html>
""",
                encoding="utf-8",
            )

            stats = optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            text = page.read_text(encoding="utf-8")

        self.assertTrue(stats.changed)
        self.assertEqual(text.count("clrs-nav-state-script"), 1)
        self.assertIn('src="clrs-reader.js"', text)
        self.assertNotIn("clrs.nav.state.v4", text)
        self.assertNotIn("clrs.nav.state.v7", text)

    def test_prunes_hidden_sidebar_modules_and_flattens_parent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            page = Path(tmp) / "index.html"
            page.write_text(
                """<!doctype html>
<html>
  <body>
    <nav class="module-tree">
      <details open><summary class="current"><a href="CLRSLean/FourthEdition/Chapter_20/" title="CLRSLean.FourthEdition.Chapter_20">Chapter 20</a></summary>
        <div class="leaf"><a href="CLRSLean/FourthEdition/Chapter_20/Helper/" title="CLRSLean.FourthEdition.Chapter_20.Helper">Helper</a></div>
      </details>
    </nav>
  </body>
</html>
""",
                encoding="utf-8",
            )

            stats = optimizer.optimize_file(page, strip_attrs_min_bytes=1_000_000)
            text = page.read_text(encoding="utf-8")

        self.assertNotIn("Chapter_20.Helper", text)
        self.assertIn('title="CLRSLean.FourthEdition.Chapter_20"', text)
        self.assertIn('<div class="leaf current">', text)
        self.assertEqual(stats.removed_nav_modules, 1)
        self.assertEqual(stats.flattened_nav_details, 1)


if __name__ == "__main__":
    unittest.main()
