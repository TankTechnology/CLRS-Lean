#!/usr/bin/env python3
"""Check the published reading contract for every fourth-edition chapter."""
from __future__ import annotations

import argparse
import gzip
import html
import json
import re
import sys
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_literate_config import parse_order_children, parse_module_titles
from scripts.reader_layout import plain_text
from scripts.inline_chapter_sections import section_anchor, extract_code_content
from scripts.literate_navigation import MODULE_TREE_RE, canonical_sections
from scripts.reader_implementation import Document, guide_links

DECLARATION_RE = re.compile(
    r'<span\b(?=[^>]*\bclass="[^"]*\bconst\b)(?=[^>]*\bid="[^"]+")'
)


def unresolved_visible_results(body: str, route: str) -> list[str]:
    """Check the actual guide links independently of the enrichment report."""
    marker = '<section class="clrs-implementation"'
    declaration_ids = {
        html.unescape(re.search(r'\bid="([^"]+)"', tag).group(1))
        for tag in re.findall(r'<span\b[^>]*>', body)
        if DECLARATION_RE.search(tag)
    }
    unresolved = []
    boundary = body.find(marker) if marker in body else len(body)
    for node, _ in guide_links(Document(body), route.strip('/').replace('/', '.')):
        if node.start >= boundary:
            continue
        raw = node.attrs['href']
        target = urlsplit(urljoin('https://reader.test/', raw))
        if target.netloc != 'reader.test' or not target.path.startswith('/CLRSLean/'):
            continue
        if target.path != '/' + route or unquote(target.fragment) not in declaration_ids:
            unresolved.append(raw)
    return unresolved


def check_budget(label: str, files: list[Path], kib: int) -> list[str]:
    """Use reproducible transfer sizes instead of wall time on shared CI runners."""
    size = sum(len(gzip.compress(path.read_bytes(), compresslevel=6)) for path in files)
    if size > kib * 1024:
        return [f'{label}: {size} gzip bytes exceeds {kib} KiB budget']
    return []


def check_chapter_budget(label: str, path: Path) -> list[str]:
    """Bound both transfer size and the HTML the browser must parse."""
    errors = check_budget(label, [path], 512)
    size = path.stat().st_size
    if size > 10 * 1024 * 1024:
        errors.append(f'{label}: {size} uncompressed HTML bytes exceeds 10 MiB budget')
    return errors


def check_reader_assets(site: Path) -> list[str]:
    assets = [*site.glob('clrs-*.js'), *site.glob('clrs-*.css')]
    errors = check_budget('reader scripts and styles', assets, 48)
    search = site / '-verso-search'
    names = list(search.glob('clrs-names.*.json'))
    core = list(search.glob('clrs-core.*.json'))
    if len(names) != 1 or len(core) != 1:
        return errors + ['search: expected one name table and one core index']
    errors.extend(check_budget('search names and core', names + core, 1024))
    box = search / 'search-box.js'
    script = box.read_text() if box.is_file() else ''
    for path in names + core:
        if f'"{path.name}"' not in script:
            errors.append(f'search: missing reference to {path.name}')
    try:
        branches = json.loads(core[0].read_bytes())['branches']
        if not isinstance(branches, dict) or not branches:
            raise ValueError
        for name in branches.values():
            if not isinstance(name, str) or not re.fullmatch(r'clrs-[a-f0-9]+\.[\w-]+\.json', name):
                raise ValueError
            if not (search / name).is_file() or not (search / name).stat().st_size:
                errors.append(f'search: missing or empty shard {name}')
    except (ValueError, KeyError, TypeError):
        errors.append('search: invalid shard manifest')
    return errors


def check_reader_site(site: Path) -> list[str]:
    errors = check_reader_assets(site)
    orders = parse_order_children((ROOT / 'literate.toml').read_text())
    section_titles = parse_module_titles((ROOT / 'literate.toml').read_text())
    coverage_path = site / 'reader-implementation-coverage.json'
    coverage = json.loads(coverage_path.read_text()) if coverage_path.is_file() else {}
    chapters = [f'CLRSLean.FourthEdition.Chapter_{n:02d}' for n in range(1, 36)]
    expected_nav = set(chapters) | canonical_sections()
    for asset in ('clrs-book.css', 'clrs-progress.js', 'clrs-progress.css',
                  'clrs-code-reader.js', 'clrs-code-reader.css', 'clrs-search-engine.js',
                  'clrs-search-page.js', 'clrs-search-page.css', 'clrs-search.js',
                  'clrs-reader.js', 'clrs-hover.js', '-clrs-hover/runtime.js', '-verso-search/reader.css',
                  'assets/clrs-lean-cover.webp', 'assets/book-closing.svg',
                  'assets/clrs-lean-social.jpg', 'assets/favicon.ico',
                  'assets/clrs-lean-icon.png', 'assets/apple-touch-icon.png'):
        if not (site / asset).is_file():
            errors.append(f'missing book asset: {asset}')
    homepage = (site / 'index.html').read_text() if (site / 'index.html').is_file() else ''
    if 'class="clrs-book-cover"' not in homepage:
        errors.append('homepage: missing book cover')
    if homepage:
        errors.extend(check_budget('homepage', [site / 'index.html'], 32))
    for module in chapters:
        path = site.joinpath(*module.split('.'), 'index.html')
        if not path.is_file():
            errors.append(f'{module}: missing chapter page')
            continue
        text = path.read_text()
        errors.extend(check_chapter_budget(module, path))
        if 'src="clrs-progress.js"' not in text:
            errors.append(f'{module}: missing chapter progress script')
        if 'class="clrs-book-pagination"' not in text:
            errors.append(f'{module}: missing sequential chapter navigation')
        if module.endswith('Chapter_35') and 'id="clrs-book-colophon"' not in text:
            errors.append(f'{module}: missing closing matter')
        nav = MODULE_TREE_RE.search(text)
        if not nav:
            errors.append(f'{module}: missing sidebar')
            continue
        titles = set(re.findall(r'title="(CLRSLean\.FourthEdition\.Chapter_[^"]+)"', nav.group()))
        if titles != expected_nav:
            errors.append(f'{module}: sidebar differs from the canonical chapter/section inventory: {sorted(titles ^ expected_nav)}')
        if 'clrs-nav-pending' in text:
            errors.append(f'{module}: navigation waits for JavaScript')
        ids = re.findall(r'\bid="([^"]+)"', text)
        id_set = set(ids)
        if len(ids) != len(id_set):
            errors.append(f'{module}: duplicate HTML IDs')
        sections = [child for child in orders.get(module, []) if child in canonical_sections()]
        for child in sections:
            section_path = site.joinpath(*child.split('.'), 'index.html')
            section_text = section_path.read_text() if section_path.is_file() else ''
            heading = re.search(r'<main\b.*?<h1\b[^>]*>(.*?)</h1>', section_text, re.S)
            expected = section_titles[child]
            if heading is None or plain_text(heading.group(1)) != expected:
                errors.append(f'{child}: section heading differs from its navigation title')
            if not DECLARATION_RE.search(section_text):
                errors.append(f'{child}: no concrete definitions or proofs in the section')
            embedded = re.search(r'<section\b[^>]*\bdata-module="' + re.escape(child) + r'"[^>]*>', text)
            if embedded is not None and not DECLARATION_RE.search(
                    extract_code_content(text[embedded.start():], child)):
                errors.append(f'{child}: chapter embeds only an overview, without concrete definitions or proofs')
            if child not in coverage:
                errors.append(f'{child}: missing implementation coverage record')
            embedded_body = extract_code_content(text[embedded.start():], child) if embedded is not None else ''
            for body, route in ((section_text, child.replace('.', '/') + '/'),
                                (embedded_body, module.replace('.', '/') + '/')):
                for href in unresolved_visible_results(body, route):
                    errors.append(f'{child}: guide result has no visible local declaration in {route}: {href}')
            for result in coverage.get(child, {}).get('resolved_guide_links', []):
                target = result['target']
                chapter_target = section_anchor(child) + '--' + target
                for body, route, identifier in (
                        (section_text, child.replace('.', '/') + '/', target),
                        (text, module.replace('.', '/') + '/', chapter_target)):
                    escaped_id = html.escape(identifier, quote=True)
                    escaped_href = html.escape(route + '#' + identifier, quote=True)
                    if (f'id="{escaped_id}"' not in body or
                            f'href="{escaped_href}"' not in body):
                        errors.append(f'{child}: result link does not reach visible implementation in {route}: {result["declaration"]}')
            anchor = section_anchor(child)
            if anchor not in id_set:
                errors.append(f'{module}: section is not embedded: {child}')
            if f'href="{module.replace(".", "/")}/#{anchor}"' not in text:
                errors.append(f'{module}: missing section anchor link: {child}')
        if sections:
            toc = re.search(r'<nav\b[^>]*class="page-toc"[^>]*>.*?</nav>', text, re.S)
            if toc is None or any(section_anchor(child) not in toc.group() for child in sections):
                errors.append(f'{module}: page TOC omits section bodies')
            if len(re.findall(r'<h1\b', text)) != 1:
                errors.append(f'{module}: expected one chapter h1')
        # Verso's base element resolves module links relative to the site root.
        for raw in re.findall(r'href="([^"]*)"', text):
            url = urlsplit(urljoin('https://reader.test/', html.unescape(raw)))
            if url.netloc != 'reader.test':
                continue
            target = site / unquote(url.path).lstrip('/')
            if url.path.endswith('/'):
                target = target / 'index.html'
            if not target.is_file():
                errors.append(f'{module}: broken local link: {raw}')
            if target == path and url.fragment and unquote(url.fragment) not in id_set:
                errors.append(f'{module}: broken same-page anchor: {raw}')
    return errors


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('site', type=Path)
    args = parser.parse_args()
    failures = check_reader_site(args.site)
    for failure in failures:
        print(failure)
    if failures:
        sys.exit(1)
    print('Reader site OK: all 35 chapters, concrete section implementations, result links, canonical navigation, inline sections and TOCs')
