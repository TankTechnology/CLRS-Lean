"""Tests for assembling the deployable CLRS-Lean literate site."""

from __future__ import annotations

import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT_PATH = Path(__file__).with_name("prepare_literate_site.py")


def load_preparer():
    spec = importlib.util.spec_from_file_location("prepare_literate_site", SCRIPT_PATH)
    assert spec is not None
    assert spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def write_module(site_root: Path, module_name: str, html: str) -> Path:
    path = site_root.joinpath(*module_name.split("."), "index.html")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(html, encoding="utf-8")
    return path


class PrepareLiterateSiteTests(unittest.TestCase):
    def test_hover_buckets_keep_ids_across_merged_shards(self) -> None:
        preparer = load_preparer()
        size = preparer.HOVER_BUCKET_SIZE
        docs = {str(key): f"<code>ℕ {key}</code>" for key in (0, size - 1, size, 3_000_000_012)}
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            original = site / "-verso-docs.json"
            original.write_text(json.dumps(docs))
            for name in preparer.HOVER_LIBRARIES:
                (site / name).write_text('// ' + name)
            preparer.prepare_hover_assets(site)
            self.assertEqual((site / '-clrs-hover/runtime.js').read_text(),
                             '// popper.js\n;\n// tippy.js\n;\n// marked.js')
            self.assertEqual(json.loads(original.read_text()), docs)
            self.assertTrue((site / "clrs-hover.js").is_file())
            buckets = list((site / "-clrs-hover").glob("*.json"))
            self.assertEqual(len(buckets), 3)
            for bucket in buckets:
                self.assertEqual(json.loads(bucket.read_text()), {
                    key: value for key, value in docs.items() if int(key) // size == int(bucket.stem)
                })

    def test_reader_replaces_only_the_verso_hover_bootstrap(self) -> None:
        preparer = load_preparer()
        other = '<script>window.onload = async () => { test(); }</script>'
        verso = '<script>window.onload = async () => { await fetch("-verso-docs.json"); }</script>'
        libraries = ''.join(f'<script src="{name}" defer="defer"></script>'
                            for name in preparer.HOVER_LIBRARIES)
        self.assertEqual(preparer.prepare_reader_html(libraries), libraries)
        result = preparer.prepare_reader_html(other + libraries + verso)
        for name in preparer.HOVER_LIBRARIES:
            self.assertNotIn(name, result)
        self.assertIn(other, result)
        self.assertNotIn("-verso-docs.json", result)
        self.assertIn(f'clrs-hover.js" defer data-bucket-size="{preparer.HOVER_BUCKET_SIZE}"', result)
        self.assertEqual(preparer.prepare_reader_html(result), result)

    def test_compacts_only_plain_whitespace_in_lean_blocks(self) -> None:
        preparer = load_preparer()
        space = '<span class="inter-text">  \n\t</span>'
        token = '<span class="inter-text" id="x"> </span><span class="inter-text">:=</span>'
        block = '<code class="hl lean block" data-lean-context="lean">'
        diagnostic = block + '<span class="has-info warning">' + space + '</span></code>'
        other = '<script>' + space + '</script>' + diagnostic + space
        actual = preparer.prepare_reader_html(other + block + token + space + '</code>')
        self.assertEqual(actual, other + block + token + '  \n\t</code>')

    def test_only_adjacent_plain_diagnostic_fragments_share_a_span(self):
        prepare = load_preparer().prepare_reader_html
        first = '<span class="text">use &lt;</span><span class="text">\n</span>'
        marked = '<span class="text" id="anchor">marked</span><span class="text">end</span>'
        message = '<code class="verso-message warning">' + first + marked + '</code>'
        result = prepare(first + message)
        self.assertEqual(result, first + message.replace(first, '<span class="text">use &lt;\n</span>'))
        self.assertEqual(result, prepare(result))

    def test_share_only_identical_self_contained_code_styles(self):
        preparer = load_preparer()
        rules = ".hl.lean { color: green }"
        page = '<head><base href="../"><style>' + rules + '</style></head>'
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp)
            shared = preparer.share_stylesheet(page, site)
            self.assertEqual(shared, preparer.share_stylesheet(page, site))
            nested = preparer.share_stylesheet(page.replace('../', '../../'), site)
            sheet, = site.glob('verso-code-*.css')
            self.assertIn(f'href="{sheet.name}"', nested)
            self.assertIn(f'href="{sheet.name}"', shared)
            self.assertEqual(sheet.read_text(), rules)
            for unsafe in (page.replace('<base href="../">', ''),
                           page.replace('green', 'url(asset)'),
                           page.replace('green', '@import other')):
                self.assertEqual(preparer.share_stylesheet(unsafe, site), unsafe)
            self.assertNotEqual(shared, preparer.share_stylesheet(page.replace('green', 'red'), site))

    def test_keep_tokens_with_anchors_or_diagnostics(self):
        preparer = load_preparer()
        block = '<code class="hl lean block">'
        token = '<span class="punctuation operator token">&lt;</span>'
        anchor = token.replace('span class', 'span id="keep" class')
        anchor += token.replace('span class', 'span data-binding="2" class')
        warning = block + '<span class="has-info warning">' + token + '</span></code>'
        self.assertEqual(preparer.prepare_reader_html(token + warning + block + anchor + token + '</code>'),
                         token + warning + block + anchor + '&lt;</code>')

    def test_parallel_algorithm_index_keeps_its_anchor_and_links_to_both_sections(self) -> None:
        preparer = load_preparer()
        chapter = "CLRSLean.FourthEdition.Chapter_26"
        legacy = chapter + ".Section_26_2_4_Algorithms"
        route = legacy.replace(".", "/") + "/"
        original = "Chapter 26 Internal Parallel-Algorithm Index"
        anchor = original.replace(" ", "-")
        source = preparer.ROOT.joinpath("src", *legacy.split(".")).with_suffix(".lean")
        introduction = source.read_text().split("## Main results")[0]
        config_text = preparer.DEFAULT_CONFIG.read_text()
        title = preparer.parse_module_titles(config_text)[legacy]
        self.assertNotIn("Internal", title)
        self.assertIn("# " + original, introduction)
        sections = preparer.parse_order_children(config_text)[chapter]
        self.assertEqual(len(sections), 3)
        self.assertNotIn(legacy, sections)
        for section in sections[1:]:
            self.assertIn("](" + section.replace(".", "/") + "/)", introduction)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            raw, site = root / "raw", root / "site"
            config = root / "literate.toml"
            config.write_text(f'[modules."{legacy}"]\ntitle = "{title}"\n')
            write_module(
                raw, chapter, '<html><head></head><body>'
                f'<main><a href="{route}">Implementation</a></main></body></html>',
            )
            write_module(
                raw, legacy,
                f'<html><head><title>{title}</title></head><body>'
                f'<main><h1 id="{anchor}">{original}</h1><nav class="page-toc">'
                f'<a href="{route}#{anchor}">{original}</a></nav></main></body></html>',
            )
            result = preparer.prepare_site(raw, site, config=config)
            page = (site / route / "index.html").read_text()
        self.assertEqual(result.inlined_sections, 0)
        self.assertIn(f'<h1 id="{anchor}">{title}</h1>', page)
        self.assertIn(f'<a href="{route}#{anchor}">{title}</a>', page)

    def test_mobile_stylesheet_keeps_only_the_root_breadcrumb(self) -> None:
        stylesheet = (
            SCRIPT_PATH.parents[1] / "docs" / "literate" / "clrs-literate.css"
        ).read_text(encoding="utf-8")

        self.assertIn(".breadcrumbs li:not(:first-child)", stylesheet)
        self.assertNotIn(
            ".breadcrumbs li:last-child:not(:first-child)", stylesheet
        )
        self.assertIn(".breadcrumbs li:not(:last-child)::after", stylesheet)

    def test_mobile_stylesheet_reflows_only_the_progress_matrix(self) -> None:
        stylesheet = (
            SCRIPT_PATH.parents[1] / "docs" / "literate" / "clrs-literate.css"
        ).read_text(encoding="utf-8")

        self.assertIn("table.clrs-progress-matrix", stylesheet)
        self.assertIn("table-layout: fixed", stylesheet)
        self.assertIn(".clrs-progress-matrix thead", stylesheet)
        self.assertIn(".clrs-progress-matrix tbody", stylesheet)
        self.assertIn(".clrs-progress-matrix tr", stylesheet)
        self.assertIn(".clrs-progress-matrix td", stylesheet)
        self.assertIn(".clrs-progress-matrix td::before", stylesheet)
        self.assertIn("content: attr(data-label)", stylesheet)

    def test_rejects_a_destination_that_contains_the_source(self) -> None:
        self.assertTrue(SCRIPT_PATH.is_file())
        preparer = load_preparer()

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            destination = root / "site"
            source = destination / "raw"
            source.mkdir(parents=True)
            stylesheet = root / "clrs-literate.css"
            stylesheet.write_text("body {}\n", encoding="utf-8")

            caught: Exception | None = None
            try:
                preparer.prepare_site(
                    source,
                    destination,
                    stylesheet=stylesheet,
                )
            except Exception as error:  # The assertions below check the contract.
                caught = error

            self.assertTrue(source.is_dir())
            self.assertIsInstance(caught, ValueError)
            self.assertIn("must not overlap", str(caught))

    def test_builds_the_same_optimized_site_used_for_pages(self) -> None:
        self.assertTrue(
            SCRIPT_PATH.is_file(),
            "prepare_literate_site.py must provide the shared assembly workflow",
        )
        preparer = load_preparer()

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "verso-output"
            destination = root / "site"
            stylesheet = root / "clrs-literate.css"
            stylesheet.write_text("body { color: black; }\n", encoding="utf-8")
            config = root / "literate.toml"

            parent = "CLRSLean.FourthEdition.Chapter_09"
            child = "CLRSLean.FourthEdition.Chapter_09.Randomized_Select"
            child_href = child.replace(".", "/") + "/"
            config.write_text(
                f'[order_children]\n"{parent}" = [\n  "{child}",\n]\n',
                encoding="utf-8",
            )
            write_module(
                source,
                parent,
                f"""<!doctype html>
<html><head><title>9.3</title></head><body>
<nav class="module-tree">
  <div class="leaf"><a href="CLRSLean/FourthEdition/Chapter_09/" title="{parent}">Chapter 9</a></div>
</nav>
<main><a href="{child_href}">Shared support page</a></main>
</body></html>
""",
            )
            write_module(
                source,
                child,
                "<html><head><title>Randomized select</title></head>"
                "<body>Expected time</body></html>\n",
            )
            destination.mkdir()
            (destination / "stale.html").write_text("stale", encoding="utf-8")

            result = preparer.prepare_site(
                source,
                destination,
                stylesheet=stylesheet,
                config=config,
                base_url="https://example.test/CLRS-Lean/",
                lastmod="2026-07-15",
            )

            parent_html = destination.joinpath(
                *parent.split("."), "index.html"
            ).read_text(encoding="utf-8")
            child_html = destination.joinpath(
                *child.split("."), "index.html"
            ).read_text(encoding="utf-8")
            sitemap = (destination / "sitemap.xml").read_text(encoding="utf-8")
            robots_path = destination / "robots.txt"
            self.assertTrue(robots_path.is_file())
            robots = robots_path.read_text(encoding="utf-8")
            stale_exists = (destination / "stale.html").exists()
            stylesheet_text = (destination / "clrs-literate.css").read_text(
                encoding="utf-8"
            )

        self.assertEqual(2, result.html_pages)
        self.assertEqual(2, result.sitemap_urls)
        self.assertEqual(0, result.inlined_chapters)
        self.assertEqual(0, result.inlined_sections)
        self.assertFalse(stale_exists)
        self.assertEqual("body { color: black; }\n", stylesheet_text)
        self.assertNotIn(f'title="{child}"', parent_html)
        self.assertIn("clrs-nav-state-script", parent_html)
        self.assertIn(
            "https://example.test/CLRS-Lean/CLRSLean/FourthEdition/Chapter_09/",
            sitemap,
        )
        self.assertIn("<lastmod>2026-07-15</lastmod>", sitemap)
        self.assertEqual(1, parent_html.count('rel="canonical"'))
        self.assertIn(
            'href="https://example.test/CLRS-Lean/CLRSLean/FourthEdition/Chapter_09/"',
            parent_html,
        )
        self.assertEqual(1, child_html.count('rel="canonical"'))
        self.assertIn(
            'href="https://example.test/CLRS-Lean/CLRSLean/FourthEdition/'
            'Chapter_09/Randomized_Select/"',
            child_html,
        )
        self.assertEqual(
            "User-agent: *\n"
            "Allow: /\n"
            "Sitemap: https://example.test/CLRS-Lean/sitemap.xml\n",
            robots,
        )

    def test_inlines_configured_sections_during_site_preparation(self) -> None:
        self.assertTrue(SCRIPT_PATH.is_file())
        preparer = load_preparer()

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "verso-output"
            destination = root / "site"
            stylesheet = root / "clrs-literate.css"
            config = root / "literate.toml"
            stylesheet.write_text("body { color: black; }\n", encoding="utf-8")
            parent = "CLRSLean.FourthEdition.Chapter_33"
            child = f"{parent}.Section_33_1_Clustering"
            child_href = child.replace(".", "/") + "/"
            config.write_text(
                f'[order_children]\n"{parent}" = [\n  "{child}",\n]\n',
                encoding="utf-8",
            )
            parent_path = write_module(
                source,
                parent,
                "<html><head><title>Chapter 33</title></head><body><main>"
                f'<section class="code-content"><a href="{child_href}">33.1</a></section>'
                "</main></body></html>",
            )
            write_module(
                source,
                child,
                "<html><head><title>33.1</title></head><body><main>"
                '<section class="code-content"><h1>33.1</h1><p>Clustering body</p>'
                f'<a href="{child_href}Rational/">Rational arithmetic</a></section>'
                "</main></body></html>",
            )
            write_module(
                source,
                f"{child}.Rational",
                "<html><head><title>Rational</title></head><body><main>"
                '<section class="code-content"><p>Rational arithmetic</p></section>'
                "</main></body></html>",
            )

            result = preparer.prepare_site(
                source,
                destination,
                stylesheet=stylesheet,
                config=config,
                base_url="https://example.test/CLRS-Lean/",
                lastmod="2026-09-09",
            )
            chapter_html = destination.joinpath(
                *parent.split("."), "index.html"
            ).read_text(encoding="utf-8")

        self.assertEqual(1, result.inlined_chapters)
        self.assertEqual(1, result.inlined_sections)
        self.assertIn("Clustering body", chapter_html)
        self.assertIn('data-clrs-inline-chapter="true"', chapter_html)
        self.assertIn(
            'href="CLRSLean/FourthEdition/Chapter_33/#clrs-inline-', chapter_html
        )


if __name__ == "__main__":
    unittest.main()
