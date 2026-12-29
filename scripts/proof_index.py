"""Link the named inventory and chapter checks to Verso definition anchors."""
from __future__ import annotations

from collections import defaultdict
from html import escape, unescape
import json
import re
from urllib.parse import quote

from scripts.check_literate_config import FOURTH_EDITION_CHAPTER_TITLES
from scripts.inline_chapter_sections import _code_content_bounds
# Keep these names available to existing users of scripts.proof_index.
from scripts.proof_contracts import ROOT, SECTION, TRUST, add_inventory, load_contracts, section_id
from scripts.reader_implementation import module_route
from scripts.reader_layout import TOC_RE

INDEX = 'CLRSLean/Status/#proof-index'
# Verso may strip data-binding on large pages. Read the actual ID including
# the prefix that keeps embedded implementations separate from native proofs.
CONST = re.compile(r'<span\b(?=[^>]*\bclass="[^"]*\bconst\b[^"]*")[^>]*\sid="([^"]+)"[^>]*>')
BINDING = re.compile(r'\bdata-binding="const-([^"]+)"')


def collect_entries(site, modules, targets, contracts):
    links = defaultdict(dict)
    # Verso replaces both punctuation and namespace separators with underscores.
    # Reversing this encoding loses names such as minimum?_inTree.
    encoded = defaultdict(list)
    for name in targets:
        encoded[re.sub('[^A-Za-z_0-9]', '___', name)].append(name)
    for module in modules:
        section = section_id(module)
        chapter = int(section.split('.')[0])
        path = module_route(module)
        text = (site / path / 'index.html').read_text(encoding='utf-8')
        for match in CONST.finditer(text):
            anchor = unescape(match[1])
            binding = BINDING.search(match[0])
            if binding:
                name = unescape(binding[1])
            else:
                candidates = encoded.get(anchor.split('--')[-1], [])
                if not candidates:
                    continue
                if len(candidates) != 1:
                    raise ValueError(f'Ambiguous stripped Verso binding: {anchor}')
                name = candidates[0]
            if name not in targets or chapter != targets[name]['chapter']:
                continue
            if section in links[name]:
                raise ValueError(f'Duplicate rendered proof in section {section}: {name}')
            links[name][section] = path + '#' + quote(anchor, safe='-._~')
    entries = []
    for name, target in targets.items():
        contract = contracts.get(name)
        required = [item['section'] for item in (contract, target.get('inventory')) if item]
        if not links[name] or any(s not in links[name] for s in required):
            raise ValueError(f'Missing rendered proof in expected section: {name}')
        entries.append(dict(**target, links=links[name], contract=contract))
    return sorted(entries, key=lambda r: (r['chapter'], not r['contract'], r['declaration']))


def render_index(entries):
    chapters = defaultdict(list)
    for entry in entries:
        chapters[entry['chapter']].append(entry)
    count = sum(bool(r['contract']) for r in entries)
    selected = sum('inventory' in r for r in entries)
    parts = [
        '<section id="proof-index" aria-labelledby="proof-title">',
        '<h2 id="proof-title">Proof index</h2>',
        f'<p>The <a href="CLRSLean/Progress/">dashboard</a> tracks {selected:,} named theorems. '
        f'This index also includes {len(entries) - selected} additional declarations from chapter tests. '
        f'{count} entries explain assumptions, execution models and cost boundaries.</p>',
        '<div class="proof-tools" hidden><label>Find a proof'
        '<input type="search" placeholder="Name, section or topic" autocomplete="off"></label>',
        '<label>Chapter<select><option value="">All chapters</option>',
    ]
    for n in chapters:
        parts.append(f'<option value="{n}">{n}. {escape(FOURTH_EDITION_CHAPTER_TITLES[n-1])}</option>')
    parts.append('</select></label><label><input type="checkbox"> With notes</label>'
                 '<button type="button">Reset</button><output aria-live="polite"></output></div>')
    for n, items in chapters.items():
        parts.append(f'<section data-chapter="{n}"><h3><a href="CLRSLean/FourthEdition/Chapter_{n:02d}/">'
                     f'{n}. {escape(FOURTH_EDITION_CHAPTER_TITLES[n-1])}</a></h3><ul>')
        for entry in items:
            note = entry['contract']
            links = entry['links']
            primary = note or entry.get('inventory')
            section = primary['section'] if primary else next(iter(links))
            attrs = f' id="claim-{note["id"]}"' if note else ''
            parts.append(f'<li{attrs}>')
            if note:
                parts.append(f'<strong>{escape(note["claim"])}</strong>')
            name = escape(entry["declaration"]).replace('.', '.<wbr>').replace('_', '_<wbr>')
            parts.append(f'<a href="{escape(links[section])}">§{section} · <code>{name}</code></a>')
            for other, url in links.items():
                if other != section:
                    parts.append(f' · <a href="{escape(url)}">§{other}</a>')
            if 'inventory' not in entry:
                parts.append(' <small>Additional check</small>')
            if note:
                parts.append(f'<p>{escape(note["assumptions"])} '
                             f'<em>{escape(note["model"])}.</em> {escape(note["cost"])}</p>')
                if note['regression']:
                    parts.append(f'<small>Regression · tests/{escape(note["regression"])}</small>')
            parts.append('</li>')
        parts.append(f'</ul><small>Chapter tests · tests/Trust/Chapter_{n:02d}.lean</small></section>')
    parts.append('<p><a href="proof-index.json" download>Download the declaration index (JSON)</a></p></section>')
    return ''.join(parts)


def add_proof_index(site, modules):
    targets, contracts = load_contracts()
    add_inventory(targets)
    entries = collect_entries(site, modules, targets, contracts)
    page = site / 'CLRSLean/Status/index.html'
    document = page.read_text(encoding='utf-8')
    _, start, end, _ = _code_content_bounds(document, 'CLRSLean.Status')
    shortcut = f'<p><a href="{INDEX}">Browse the proof index</a></p>'
    body, matches = re.subn(r'</h1>', '</h1>' + shortcut, document[start:end], count=1)
    if not matches or 'id="proof-index"' in body:
        raise ValueError('Expected a fresh Proof Status page with a heading')
    document = document[:start] + body + render_index(entries) + document[end:]
    item = f'<li class="toc-level-2"><a href="{INDEX}">Proof index</a></li>'
    document = TOC_RE.sub(lambda m: m[0].replace('</ul>', item + '</ul>', 1), document, count=1)
    page.write_text(document, encoding='utf-8')
    (site / 'proof-index.json').write_text(
        json.dumps(entries, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
