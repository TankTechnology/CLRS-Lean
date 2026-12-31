#!/usr/bin/env python3
"""Assemble the optimized static site used by local previews and GitHub Pages."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import shutil
import sys
from dataclasses import dataclass
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts.check_literate_config import parse_order_children, parse_module_titles
from scripts.check_literate_rendering import check_site
from scripts.generate_sitemap import (
    iter_html_pages,
    normalize_base_url,
    page_url,
    render_sitemap,
)
from scripts.optimize_literate_html import (
    READER_PARENT_ROUTES, VERSO_HOVER_SCRIPT_RE, iter_html_files, optimize_file, reserve_code_heights,
)
from scripts.inline_chapter_sections import compose_chapter_pages
from scripts.reader_assets import ReaderAssets
from scripts.reader_tokens import compact_pages
from scripts.literate_navigation import SidebarCache
from scripts.reader_layout import reader_chrome, canonical_section_title
from scripts.prepare_search_assets import prepare_search_assets, search_stylesheet
from scripts.book_presentation import book_metadata, present_book
from scripts.reader_implementation import enrich_sections, section_companions
from scripts.proof_index import add_proof_index


DEFAULT_BASE_URL = "https://tanktechnology.github.io/CLRS-Lean/"
DEFAULT_STYLESHEET = ROOT / "docs/literate/clrs-literate.css"
DEFAULT_CONFIG = ROOT / "literate.toml"
HOVER_BUCKET_SIZE = 256
HOVER_LIBRARIES = ('popper.js', 'tippy.js', 'marked.js')
LEAN_BLOCK = re.compile(r'<code class="hl lean block"[^>]*>.*?</code>', re.DOTALL)
WHITESPACE_SPAN = re.compile(r'<span class="inter-text">([ \t\r\n]+)</span>')


def prepare_hover_assets(site: Path) -> None:
    """Keep the original Verso endpoint and serve small groups of nearby IDs."""
    shutil.copy2(ROOT / "docs/literate/clrs-hover.js", site / "clrs-hover.js")
    docs = site / "-verso-docs.json"
    if not docs.is_file():
        return
    buckets: dict[int, dict[str, str]] = {}
    for key, value in json.loads(docs.read_bytes()).items():
        if not key.isdecimal() or not isinstance(value, str):
            raise ValueError(f"Unexpected Verso hover entry: {key!r}")
        buckets.setdefault(int(key) // HOVER_BUCKET_SIZE, {})[key] = value
    directory = site / "-clrs-hover"
    directory.mkdir(exist_ok=True)
    # These classic scripts require Popper before Tippy. Serve all three in
    # their original order in one request alongside the first documentation hit.
    libraries = [site / name for name in HOVER_LIBRARIES]
    if all(path.is_file() for path in libraries):
        (directory / 'runtime.js').write_bytes(b'\n;\n'.join(path.read_bytes() for path in libraries))
    for bucket, entries in buckets.items():
        (directory / f"{bucket}.json").write_text(
            json.dumps(entries, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")


# Only plain, anonymous punctuation in Lean blocks can lose its inert wrapper.
# Anchors, bindings, hovers, diagnostic markup and escaped token text remain intact.
INERT_TOKEN = re.compile(
    r'<span class="(?:punctuation (?:bracket|operator|separator)|built-in delim) token">([^<>]*)</span>')
VERSO_STYLE = re.compile(r'<style>(\s*\.hl\.lean\s*\{.*?)</style>', re.S)
VERSO_MESSAGE = re.compile(r'<code class="verso-message [^"]+">.*?</code>', re.S)
MESSAGE_TEXT = re.compile(r'(?:<span class="text">[^<>]*</span>){2,}')


def share_stylesheet(text: str, site: Path) -> str:
    """Verso pages use a root base URL. Share identical, URL-independent rules in place."""
    if '<base href=' not in text:
        return text

    def replace(match):
        body = match[1]
        if 'url(' in body.lower() or '@import' in body.lower():
            return match[0]
        digest = hashlib.sha256(body.encode()).hexdigest()[:20]
        path = site / f'verso-code-{digest}.css'
        if not path.exists():
            path.write_text(body)
        return f'<link rel="stylesheet" href="{path.name}">'

    head, end, rest = text.partition('</head>')
    return VERSO_STYLE.sub(replace, head) + end + rest if end else text


def prepare_reader_html(text: str) -> str:
    """Trim inert markup before combining sections into the long chapter pages."""
    def compact_message(match: re.Match[str]) -> str:
        # Lean emits a separate text span for each fragment, including blank
        # strings. Keep highlighting, line breaks and the whole diagnostic.
        return MESSAGE_TEXT.sub(
            lambda run: run[0].replace('</span><span class="text">', ''), match[0])

    def compact_block(match: re.Match[str]) -> str:
        block = match.group()
        if 'class="has-info' in block or '<script' in block or '<style' in block:
            return block
        block = INERT_TOKEN.sub(r'\1', block)
        return WHITESPACE_SPAN.sub(r'\1', block)

    def replace_hover(match: re.Match[str]) -> str:
        if 'fetch("-verso-docs.json")' not in match.group():
            return match.group()
        return f'\n    <script src="clrs-hover.js" defer data-bucket-size="{HOVER_BUCKET_SIZE}"></script>'

    if 'fetch("-verso-docs.json")' in text:
        text = VERSO_HOVER_SCRIPT_RE.sub(replace_hover, text)
        if 'fetch("-verso-docs.json")' in text:
            raise ValueError("Verso hover bootstrap changed")
        for name in HOVER_LIBRARIES:
            text = text.replace(f'<script src="{name}" defer="defer"></script>', '')
    text = VERSO_MESSAGE.sub(compact_message, text)
    return reserve_code_heights(LEAN_BLOCK.sub(compact_block, search_stylesheet(text)))


@dataclass(frozen=True)
class SitePreparationResult:
    html_pages: int
    optimized_pages: int
    sitemap_urls: int
    inlined_chapters: int
    inlined_sections: int


def prepare_site(
    source: Path,
    destination: Path,
    *,
    stylesheet: Path = DEFAULT_STYLESHEET,
    config: Path = DEFAULT_CONFIG,
    base_url: str = DEFAULT_BASE_URL,
    lastmod: str | None = None,
    strip_attrs_min_bytes: int = 1_000_000,
) -> SitePreparationResult:
    """Copy, optimize, validate, and index one Verso output directory."""
    source = source.resolve()
    destination = destination.resolve()
    stylesheet = stylesheet.resolve()
    config = config.resolve()

    if not source.is_dir():
        raise ValueError(f"Verso output does not exist or is not a directory: {source}")
    if not stylesheet.is_file():
        raise ValueError(f"stylesheet does not exist or is not a file: {stylesheet}")
    if not config.is_file():
        raise ValueError(f"literate config does not exist or is not a file: {config}")
    if (
        destination == source
        or source in destination.parents
        or destination in source.parents
    ):
        raise ValueError("source and destination must not overlap")

    if destination.exists():
        shutil.rmtree(destination)
    shutil.copytree(source, destination)
    shutil.copy2(stylesheet, destination / "clrs-literate.css")
    for asset in ("clrs-reader.js", "clrs-prefetch.js", "clrs-book.css", "clrs-search.js",
                  "clrs-progress.js", "clrs-progress.css", "clrs-code-reader.js",
                  "clrs-code-reader.css", "clrs-search-page.css"):
        shutil.copy2(ROOT / "docs/literate" / asset, destination / asset)
    shutil.copytree(ROOT / "docs/literate/assets", destination / "assets", dirs_exist_ok=True)

    prepare_search_assets(destination)
    prepare_hover_assets(destination)

    html_files = list(iter_html_files([destination]))
    optimized_pages = 0
    sidebar_cache = SidebarCache(READER_PARENT_ROUTES)
    assets = ReaderAssets(destination)
    for html_file in html_files:
        canonical_url = (
            None
            if html_file.name == "404.html"
            else page_url(destination, html_file, base_url)
        )
        if optimize_file(
            html_file,
            strip_attrs_min_bytes,
            canonical_url=canonical_url,
            sidebar_cache=sidebar_cache,
        ).changed:
            optimized_pages += 1
        route = html_file.relative_to(destination).as_posix()
        if route.endswith("index.html"):
            route = route[:-len("index.html")] or "./"
        text = html_file.read_text(encoding="utf-8")
        updated = book_metadata(reader_chrome(prepare_reader_html(text), route), base_url)
        updated = share_stylesheet(updated, destination)
        updated = assets.prepare(updated)
        if updated != text:
            html_file.write_text(updated, encoding="utf-8")

    config_text = config.read_text(encoding="utf-8")
    order_children = parse_order_children(config_text)
    titles = parse_module_titles(config_text)
    reader_sections = [
        child for parent, children in order_children.items()
        if parent.startswith('CLRSLean.FourthEdition.Chapter_') and parent.count('.') == 2
        for child in children
        if child.startswith(parent + '.Section_') and child.count('.') == 3
    ]
    # Keep the old fragment and route usable without adding a duplicate
    # section to Chapter 26 or the fourth-edition sidebar.
    legacy_index = 'CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms'
    for child in [*reader_sections, legacy_index]:
        path = destination.joinpath(*child.split("."), "index.html")
        if child in titles and path.is_file():
            text = path.read_text(encoding="utf-8")
            updated = canonical_section_title(text, titles[child])
            if updated != text:
                path.write_text(updated, encoding="utf-8")
    selections = json.loads((ROOT / 'docs/literate/reader-implementations.json').read_text())
    implementation = enrich_sections(destination, reader_sections, selections,
                                     section_companions(ROOT, reader_sections))
    (destination / 'reader-implementation-coverage.json').write_text(
        json.dumps(implementation.coverage, indent=2) + '\n', encoding='utf-8')
    experiment_count = 0
    if config == DEFAULT_CONFIG.resolve():
        from scripts.experiment_pages import prepare_experiments
        experiment_count = prepare_experiments(destination, base_url)
    composition = compose_chapter_pages(destination, order_children)
    present_book(destination)
    if config == DEFAULT_CONFIG.resolve():
        add_proof_index(destination, reader_sections)
    compact_pages(destination, assets)

    failures = check_site(destination)
    if failures:
        details = "\n  ".join(failures)
        raise ValueError(f"literate rendering checks failed:\n  {details}")

    if config == DEFAULT_CONFIG.resolve():
        from scripts.audit_reader_book import audit
        book_audit = audit(destination)
        (destination / 'reader-book-audit.json').write_text(
            json.dumps(book_audit, indent=2) + '\n', encoding='utf-8')
        if book_audit['errors']:
            raise ValueError('whole-book audit failed:\n  ' + '\n  '.join(book_audit['errors']))

    sitemap_pages = iter_html_pages(destination)
    if not sitemap_pages:
        raise ValueError(f"no HTML pages found under {destination}")
    sitemap_urls = [page_url(destination, page, base_url) for page in sitemap_pages]
    sitemap_lastmod = lastmod or dt.datetime.now(dt.timezone.utc).date().isoformat()
    (destination / "sitemap.xml").write_text(
        render_sitemap(sitemap_urls, sitemap_lastmod),
        encoding="utf-8",
        newline="",
    )
    sitemap_url = normalize_base_url(base_url) + "sitemap.xml"
    (destination / "robots.txt").write_text(
        "User-agent: *\n"
        "Allow: /\n"
        f"Sitemap: {sitemap_url}\n",
        encoding="utf-8",
        newline="",
    )

    return SitePreparationResult(
        html_pages=len(html_files) + experiment_count,
        optimized_pages=optimized_pages,
        sitemap_urls=len(sitemap_urls),
        inlined_chapters=composition.chapters,
        inlined_sections=composition.sections,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "source", type=Path, help="Raw Verso literate-html output directory."
    )
    parser.add_argument(
        "destination", type=Path, help="Deployable static-site directory."
    )
    parser.add_argument(
        "--config",
        type=Path,
        default=DEFAULT_CONFIG,
        help="Literate configuration that defines direct chapter sections.",
    )
    parser.add_argument(
        "--stylesheet",
        type=Path,
        default=DEFAULT_STYLESHEET,
        help="Stylesheet copied to clrs-literate.css in the destination.",
    )
    parser.add_argument(
        "--base-url",
        default=DEFAULT_BASE_URL,
        help="Canonical public base URL used in sitemap.xml.",
    )
    parser.add_argument(
        "--lastmod",
        help="ISO date written into sitemap.xml (defaults to the current UTC date).",
    )
    args = parser.parse_args()

    result = prepare_site(
        args.source,
        args.destination,
        stylesheet=args.stylesheet,
        config=args.config,
        base_url=args.base_url,
        lastmod=args.lastmod,
    )
    print(
        f"prepared {args.destination}: {result.html_pages} HTML pages, "
        f"{result.optimized_pages} changed, {result.sitemap_urls} sitemap URLs, "
        f"{result.inlined_sections} sections in {result.inlined_chapters} chapters"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
