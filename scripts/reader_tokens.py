"""Leave code, declarations and links in HTML, defer anonymous highlighting spans."""

from __future__ import annotations

import html
import json
import re
from pathlib import Path

from scripts.reader_assets import ReaderAssets


MIN_BYTES = 1024 * 1024
# Leave opening examples fully decorated even before JavaScript has executed.
EAGER_PREFIX = 110_000
# Stable numeric codes mirror TOKEN_CLASSES in clrs-hover.js. Unknown classes
# retain their full name. Numeric bindings are Verso's local k:<integer> keys.
TOKEN_CLASSES = ('var', 'keyword', 'punctuation bracket', 'literal number',
                 'built-in delim', 'punctuation separator', 'const', 'const anon-ctor')
BOX = re.compile(r'<div class="code-box"(?: style="--clrs-lines:\d+")?>(.*?)</div>', re.S)
COMMAND = re.compile(r'(<code class="hl lean block" data-lean-context="lean")>(.*?)</code>(?!</span></span>)', re.S)
# Accept only the simple, flat grammar emitted by compact_lean_box. In particular,
# diagnostics stay intact and unrecognized nested markup aborts compaction.
PART = re.compile(
    r'(?P<text>[^<]+)'
    r'|<span class="(?P<kind>[a-z -]+) token"'
    r'(?: data-binding="(?P<key>[^"]*)")?'
    r'(?: data-verso-hover="(?P<hover>[0-9]+)")?>(?P<label>[^<]+)</span>'
    r'|<span class="inter-text">(?P<space>[ \t\n]+)</span>'
    r'|<a [^>]+>(?:[^<]*|<span [^>]+>[^<]*</span>)</a>'
    r'|<span [^>]* id="[^"]+"[^>]*>[^<]*</span>'
    r'|(?P<diagnostic><span class="(?:has-info [a-z]+|hover-container)">)'
)
SPAN_TAG = re.compile(r'</?span\b[^>]*>')


def diagnostic_end(body: str, pos: int) -> int | None:
    """Skip a complete diagnostic, including any nested Lean message and link."""
    depth = 1
    for tag in SPAN_TAG.finditer(body, pos):
        depth += -1 if tag[0].startswith('</') else 1
        if depth == 0:
            return tag.end()
    return None


def units(raw: str) -> int:
    """Offsets into DOM text nodes use decoded UTF-16, including surrogate pairs."""
    value = html.unescape(raw) if '&' in raw else raw
    return len(value) if value.isascii() else len(value.encode('utf-16-le')) // 2


def compact_body(start: str, body: str, depth: int = 0) -> str:
    """Encode spans only within their own parent. Preserve diagnostic text verbatim."""
    unchanged = start + '>' + body
    if len(body) < 400 or '\r' in body or depth >= 32:
        return unchanged
    tokens, pieces = [], []
    pos = gap = 0
    while pos < len(body):
        part = PART.match(body, pos)
        if part is None:
            return unchanged
        pos = part.end()
        if part['diagnostic']:
            end = diagnostic_end(body, pos)
            if end is None:
                return unchanged
            if 'hover-container' in part[0]:
                pieces.append(body[part.start():end])
            else:
                nested = compact_body(part[0][:-1], body[pos:end-7], depth + 1)
                pieces.append(nested + '</span>')
            pos = end
        elif part['space']:
            pieces.append(part['space'])
            gap += len(part['space'])
        elif part['label']:
            key, hover = part['key'], part['hover']
            if key:
                key = html.unescape(key)
            if key and re.fullmatch(r'k:(0|[1-9][0-9]{0,11})', key):
                key = int(key[2:])
            width = units(part['label'])
            kind = part['kind']
            entry = [gap, width, TOKEN_CLASSES.index(kind) if kind in TOKEN_CLASSES else kind]
            if key is not None or hover is not None:
                entry.append(key)
            if hover is not None:
                entry.append(hover)
            tokens.append(entry)
            gap = 0
            pieces.append(part['label'])
        else:
            # Children with their own markup (links, IDs) stay live, and are
            # deliberately excluded from the direct text node coordinate space.
            if part['text']:
                gap += units(part['text'])
            pieces.append(part[0])
    if not tokens:
        return start + '>' + ''.join(pieces)
    if len(tokens) < 4 and not any('data-clrs-tokens=' in piece for piece in pieces):
        return unchanged
    data = json.dumps(tokens, ensure_ascii=False, separators=(',', ':'))
    data = html.escape(data, quote=False).replace("'", '&#39;')
    return f"{start} data-clrs-tokens='{data}'>" + ''.join(pieces)


def defer_tokens(page: str) -> str:
    """Keep the first screen immediately interactive, including hover targets."""
    if '<script src="clrs-hover.js"' not in page:
        return page

    def compact_box(match: re.Match[str]) -> str:
        if match.start() < EAGER_PREFIX:
            return match[0]
        return COMMAND.sub(lambda m: compact_body(*m.groups()) + '</code>', match[0])

    return BOX.sub(compact_box, page)


def compact_pages(site: Path, assets: ReaderAssets) -> None:
    root = site / 'CLRSLean/FourthEdition'
    for path in [site / 'index.html', *root.rglob('index.html')]:
        cover = path == site / 'index.html'
        if cover and not path.is_file():
            continue
        large = path.stat().st_size >= MIN_BYTES
        if not cover and not large and not path.parent.name.startswith('Chapter_'):
            continue
        page = path.read_text(encoding='utf-8')
        updated = assets.prioritize(defer_tokens(page) if large else page, cover=cover)
        if updated != page:
            path.write_text(updated, encoding='utf-8')
