"""Link the named inventory and chapter checks to Verso definition anchors."""
from __future__ import annotations

import csv
from collections import defaultdict
from html import escape, unescape
import json
from pathlib import Path
import re
from urllib.parse import quote

from scripts.check_literate_config import FOURTH_EDITION_CHAPTER_TITLES
from scripts.check_repository import strip_lean_comments_and_strings
from scripts.inline_chapter_sections import _code_content_bounds
from scripts.literate_navigation import canonical_sections
from scripts.reader_implementation import module_route
from scripts.reader_layout import TOC_RE

ROOT = Path(__file__).resolve().parents[1]
INDEX = 'CLRSLean/Status/#proof-index'
TRUST = re.compile(r'^#assert_axioms[ \t]+(CLRS\.\S+)', re.M)
SECTION = re.compile(r'\.Chapter_(\d+)\.Section_\d+_(\d+)_')
# Verso may strip data-binding on large pages. Read the actual ID including
# the prefix that keeps embedded implementations separate from native proofs.
CONST = re.compile(r'<span\b(?=[^>]*\bclass="[^"]*\bconst\b[^"]*")[^>]*\sid="([^"]+)"[^>]*>')
BINDING = re.compile(r'\bdata-binding="const-([^"]+)"')


def section_id(module):
    match = SECTION.search(module)
    if not match:
        raise ValueError(f'Not a reader section: {module}')
    return '.'.join(str(int(part)) for part in match.groups())


def load_contracts(root=ROOT):
    """Validate stable IDs, chapter ownership and links to elaborated examples."""
    with (root / 'docs/literate/proof-contracts.csv').open(encoding='utf-8', newline='') as stream:
        rows = list(csv.DictReader(stream))
    fields = {'id', 'section', 'declaration', 'claim', 'assumptions', 'model', 'cost', 'regression'}
    if any(set(row) != fields or None in row.values() for row in rows):
        raise ValueError('Malformed proof contract row')
    sections = {section_id(module) for module in canonical_sections()}
    ids, contracts, targets = set(), {}, {}
    for chapter in range(1, 36):
        test = f'tests/Trust/Chapter_{chapter:02d}.lean'
        text = strip_lean_comments_and_strings((root / test).read_text(encoding='utf-8'))
        names = TRUST.findall(text)
        if chapter > 1 and not names:
            raise ValueError(f'No public trust declarations in {test}')
        for name in names:
            if name in targets:
                raise ValueError(f'Duplicate trust declaration: {name}')
            targets[name] = dict(chapter=chapter, declaration=name, test=test)
        for row in rows:
            if row['section'].split('.')[0] != str(chapter):
                continue
            name, key = row['declaration'], row['id']
            if (not re.fullmatch(r'[a-z][a-z0-9-]*', key) or key in ids or name in contracts
                    or row['section'] not in sections or name not in names
                    or any(not v.strip() for k, v in row.items() if k != 'regression')):
                raise ValueError(f'Invalid or duplicate proof contract: {key}')
            # Lean checks the proposition. This check guards against replacing
            # the example with a bare #check or a name in a comment.
            if not re.search(r':=\s*' + re.escape(name) + r'(?=\s|$)', text):
                raise ValueError(f'{test}: missing typed contract for {name}')
            regression = row['regression']
            if regression:
                if (not re.fullmatch(r"Chapter_[0-9]{2}_[A-Za-z0-9_]+\.lean", regression)
                        or not regression.startswith(f"Chapter_{chapter:02d}_")
                        or not (root / "tests" / regression).is_file()):
                    raise ValueError(f'Unknown regression: {regression}')
                case = (root / 'tests' / regression).read_text(encoding='utf-8')
                if name.rsplit('.', 1)[1] not in strip_lean_comments_and_strings(case):
                    raise ValueError(f'{regression}: missing {name}')
            ids.add(key)
            contracts[name] = row
    if not rows or len(rows) != len(ids):
        raise ValueError('Missing contracts or unknown chapter')
    return targets, contracts


def add_inventory(targets, root=ROOT):
    """One primary fourth-edition section per theorem, even for shared sources."""
    with (root / 'docs/clrs-theorems.csv').open(encoding='utf-8', newline='') as stream:
        for row in csv.DictReader(stream):
            name, section = row['declaration'], row['section_no']
            chapter = int(section.split('.')[0])
            target = targets.setdefault(name, dict(
                chapter=chapter, declaration=name, test='tests/Trust/TheoremInventory.lean'))
            if 'inventory' in target or target['chapter'] != chapter:
                raise ValueError(f'Duplicate or misplaced inventory declaration: {name}')
            target['inventory'] = dict(section=section, module=row['module'],
                                       line=int(row['line']), type_hash=row['type_hash'])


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
