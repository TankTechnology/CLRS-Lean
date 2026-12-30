"""Build static, individually addressable experiment pages from the checked Lean export."""
from __future__ import annotations

from html import escape as esc
import json
from pathlib import Path
import shlex
import shutil

from scripts.check_experiments import (
    EVIDENCE, ROOT, SAMPLES, catalog, commands, relations, source_for,
    validate_declarations, validate_replays,
)
from scripts.check_literate_config import canonical_sections
from scripts.proof_contracts import section_id
from scripts.reader_layout import HEADING_RE

ASSETS = ('clrs-experiments.css', 'clrs-experiments.js')
CATEGORIES = ('Sorting and selection', 'Data structures', 'Dynamic programming and optimization',
              'Graph algorithms', 'Matrix algorithms', 'String matching')


def category(row):
    chapter = int(row['section'].split('.')[0])
    if chapter in (4, 28):
        return CATEGORIES[4]
    if chapter == 32:
        return CATEGORIES[5]
    if row['id'] == 'priority-queue':
        return CATEGORIES[1]
    if chapter <= 9:
        return CATEGORIES[0]
    if chapter in (14, 15, 33):
        return CATEGORIES[2]
    return CATEGORIES[3] if chapter >= 20 else CATEGORIES[1]


def book_route(module):
    return module.replace('.', '/') + '/'


def insert_entry(text, row):
    """Add a normal link before chapter composition so both reading paths work."""
    match = HEADING_RE.search(text, text.index('<main'))
    if not match or match[1] != '1':
        raise ValueError(f'Cannot locate section title for {row["id"]}')
    link = (f'<a class="clrs-replay" href="experiments/{row["id"]}/">'
            f'Replay {esc(row["title"])} <span aria-hidden="true">↗</span></a>')
    return text[:match.end()] + link + text[match.end():]


def document(title, body, path, base):
    prefix = '../../' if path else '../'
    canonical = base.rstrip('/') + '/experiments/' + path
    return f'''<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{esc(title)} · CLRS-Lean</title>
  <meta name="description" content="Read a Lean execution alongside its algorithm, assumptions, and checked proof.">
  <link rel="canonical" href="{esc(canonical)}">
  <link rel="icon" href="{prefix}assets/favicon.ico">
  <link rel="stylesheet" href="{prefix}clrs-experiments.css">
  <script defer src="{prefix}clrs-experiments.js"></script>
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<header class="mast"><a class="brand" href="{prefix}">CLRS<span>–</span>Lean</a>
<nav aria-label="Book"><a href="{prefix}CLRSLean/FourthEdition/">Contents</a>
<a href="{prefix}experiments/">Experiments</a><a href="{prefix}CLRSLean/Status/#proof-index">Proof index</a></nav></header>
<main id="main">{body}</main>
<footer>CLRS-Lean · Fourth edition <a href="{prefix}">Return to the book ↑</a></footer>
</body>
</html>
'''


def listing(rows, labs):
    sections = []
    for group in CATEGORIES:
        links = []
        for r in rows:
            if category(r) != group:
                continue
            lab = labs.get(r['id'])
            mode = 'replay' if lab else 'cost' if r['cost'] else 'proof'
            label = f'{len(lab["cases"])} inputs' if lab else 'Cost proof' if r['cost'] else 'Correctness'
            links.append(f'<li data-mode="{mode}" data-id="{r["id"]}"><a href="{r["id"]}/">'
                         f'<span class="num">§{r["section"]}</span><span>{esc(r["title"])}</span>'
                         f'<span class="kind">{label} ↗</span></a></li>')
        sections.append(f'<section class="group"><h2>{group}</h2><ol>{"".join(links)}</ol></section>')
    return f'''<div class="kicker">Fourth edition / Companion</div><h1>Algorithm experiments</h1>
<p class="lead">Step through a Lean execution. Compare the work it did with the bound proved for that algorithm.</p>
<div class="spotlight"><a href="dijkstra/">Follow a shortest path ↗</a>
<a href="kmp/">Find overlapping matches ↗</a><a href="hungarian/">Check an assignment ↗</a></div>
<div class="tools" hidden><label>Find an algorithm<input type="search" placeholder="Title or section" autocomplete="off"></label>
<label>Evidence<select><option value="all">All algorithms</option><option value="replay">Interactive replays</option>
<option value="cost">With measured cost</option></select></label>
<output aria-live="polite"></output></div>
<p class="summary">{len(rows)} verified implementations · {sum(bool(r['cost']) for r in rows)} measured · {len(labs)} interactive</p>
<div class="catalog">{"".join(sections)}</div>'''


def graph_figure(text, frame, marker):
    """Lay out the small directed graphs exported by GraphReplay. Never solve a graph here."""
    import math
    import re

    match = re.fullmatch(r'Vertices 0…(\d+)(?: · source (\d+))? · (.+)', text)
    if not match:
        raise ValueError(f'Unexpected graph input {text}')
    last, source, raw = match.groups()
    n = int(last) + 1
    layouts = {
        2: [(96, 87), (258, 87)],
        4: [(35, 90), (164, 35), (164, 145), (306, 90)],
        5: [(35, 90), (164, 35), (164, 145), (306, 90), (391, 90)],
    }
    coords = layouts[n]
    edges = []
    for arc in raw.split(', '):
        edge = re.fullmatch(r'(\d+) → (\d+) \((-?\d+)\)', arc)
        if not edge:
            raise ValueError(f'Unknown graph edge {arc}')
        edges.append(tuple(map(int, edge.groups())))
    mark = re.fullmatch(r'(?:Settle vertex|Distances from) (\d+)', frame['label'])
    focus = int(mark[1]) if mark else int(source) if source else None
    cells = frame['cells']
    if len(cells) == n + 1:
        cells = cells[1:]  # Johnson's super-source is listed separately in the vector.
    if cells and len(cells) != n:
        raise ValueError('Frame width disagrees with the input graph')
    width = 430 if n == 5 else 346
    paths = [f'<svg viewBox="0 0 {width} 200" class="network" aria-hidden="true">',
             f'<defs><marker id="{marker}" markerWidth="8" markerHeight="8" refX="7" refY="4" '
             'orient="auto"><path d="M0 0 L8 4 L0 8 Z"/></marker></defs>']
    for u, v, w in edges:
        x, y = coords[u]
        a, b = coords[v]
        if u == v:
            path = f'M{x-14} {y-13} c-44 -60 72 -60 29 -3'
            tx, ty = x, y - 69
        else:
            dx, dy = a - x, b - y
            length = math.hypot(dx, dy)
            dx, dy = dx / length, dy / length
            gap = 8 if any((v, u) == e[:2] for e in edges) else 0
            path = (f'M{x+dx*20-dy*gap:g} {y+dy*20+dx*gap:g} '
                    f'L{a-dx*23-dy*gap:g} {b-dy*23+dx*gap:g}')
            tx, ty = (x+a)/2 - dy*(gap+13), (y+b)/2 + dx*(gap+13)
        paths.append(f'<path d="{path}" class="edge" marker-end="url(#{marker})"/>'
                     f'<text x="{tx:g}" y="{ty:g}">{w}</text>')
    for i, (x, y) in enumerate(coords):
        active = 'active' if i == focus else 'vertex'
        paths.append(f'<g class="{active}" transform="translate({x} {y})">'
                     f'<circle r="19"/><text>{i}</text></g>')
        if cells:
            # Keep distance labels off the vertical arc between the two middle vertices.
            tx = x + 37 if i == 1 and n >= 4 else x
            ty = y if i == 1 and n >= 4 else y + 35
            paths.append(f'<text class="distance" x="{tx}" y="{ty}">{esc(cells[i])}</text>')
    return ''.join(paths) + '</svg>'


def frame_markup(frame, index, figure=''):
    cells = ''.join(f'<li>{esc(item)}</li>' for item in frame['cells'])
    return (f'<div class="frame"><span class="kicker">Step {index}</span>'
            f'<h3>{esc(frame["label"])}</h3>{figure}<ol class="cells">{cells}</ol>'
            f'<p>{esc(frame["note"])}</p></div>')


def sample_markup(case, index, key):
    m = case['metric']
    def figure(f, i):
        if key in ('bellman-ford', 'dijkstra', 'johnson'):
            return graph_figure(case['input'], f, f'arrow-{index}-{i}')
        return ''
    frames = ''.join(frame_markup(f, i, figure(f, i)) for i, f in enumerate(case['frames'], 1))
    n = len(case['frames'])
    title = 'Proved exact count' if m['exact'] else 'Proved upper bound'
    return f'''<article class="sample" id="case-{index}">
<h3 class="sample-name">{esc(case['name'])}</h3>
<p class="input"><b>Input</b> {esc(case['input'])}</p>
<div class="stage">
<div class="frames" aria-live="polite" aria-atomic="true">{frames}</div>
<div class="controls" hidden>
<button type="button" data-move="-1" aria-label="Previous step">←</button>
<input aria-label="Execution step" type="range" min="1" max="{n}" value="1">
<output>1 / {n}</output>
<button type="button" data-move="1" aria-label="Next step">→</button></div>
</div>
<div class="result"><b>Result</b> {esc(case['output'])}</div>
<div class="analysis"><div><b>Measured</b><strong>{m['count']:,}</strong>{esc(m['unit'])}</div>
<div><b>{title}</b><strong>{m['limit']:,}</strong>{esc(m['formula'])}</div></div>
</article>'''


def proof_markup(row, decls, related, titles):
    entries = []
    seen = set()
    def excerpt(name, label, claim='', peers=()):
        if not name or name in seen:
            return
        seen.add(name)
        loc = decls[name]
        source = source_for(loc)
        links = ' · '.join(f'<a href="../{key}/">{esc(titles[key])}</a>'
                           for key in peers if key != row['id'])
        more = f'<p>Compare with {links}</p>' if links else ''
        note = f'<p>{esc(claim)}</p>' if claim else ''
        entries.append(f'<details><summary><b>{label}</b> <code>{esc(name)}</code></summary>{note}{more}'
                       f'<p>{esc(loc["module"])} · lines {loc["line"]}–{loc["end"]}</p>'
                       f'<pre tabindex="0"><code>{esc(source)}</code></pre></details>')

    excerpt(row['run'], 'Implementation')
    excerpt(row['correctness'], 'Correctness and cost' if row['correctness'] == row['cost'] else 'Correctness')
    excerpt(row['cost'], 'Cost')
    for item in related:
        excerpt(item['declaration'], item['role'], item['claim'],
                item['entries'].split() if item['role'] == 'Agreement' else ())
    return ''.join(entries)


def local_example(command):
    if not command:
        return ''
    path, payload = command
    shell = f"lake build CLRSLean.Experiments\nprintf '%s\\n' {shlex.quote(payload)} | lake env lean --run {path}"
    return f'''<details class="local"><summary>Run your own input in Lean</summary>
<p>From the repository root, build once and edit the JSON in the second command.</p>
<pre tabindex="0"><code>{esc(shell)}</code></pre></details>'''


def provenance(related):
    projection = next((r for r in related if r['role'] == 'Projection'), None)
    if projection:
        return 'Proved state projection. ' + projection['claim']
    return 'Explanatory summary. The frames illustrate the run. The proofs below cover the stated results and work.'


def detail(row, module, lab, decls, related, titles, command):
    title = esc(row['title'])
    work = ''
    if lab:
        legend = ('<p class="caption">Arrows carry weights. Rust labels show distances or potentials. '
                  'The filled circle marks the active vertex or source.</p>'
                  if row['id'] in ('bellman-ford', 'dijkstra', 'johnson') else '')
        options = ''.join(f'<option value="{i}">{esc(c["name"])}</option>'
                          for i, c in enumerate(lab['cases'], 1))
        samples = ''.join(sample_markup(c, i, row['id']) for i, c in enumerate(lab['cases'], 1))
        work = f'''<p class="lead">{esc(lab['question'])}</p>
<section class="experiment" aria-label="Recorded execution">
<div class="chooser" hidden><label for="example">Replay input</label>
<select id="example">{options}</select></div>
{legend}{samples}
<aside><b>What to watch</b> {esc(lab['invariant'])}</aside>
<p class="caption provenance">{esc(provenance(related))}</p>
</section>'''
    else:
        work = '<p class="lead">Inspect the executable definition and its proof below.</p>'
    unit = f'<dt>Work unit</dt><dd>{esc(row["unit"])}</dd>' if row['cost'] else ''
    return f'''<div class="kicker"><a href="../">Experiments</a> / {category(row)}</div>
<h1>{title}</h1>
<a class="read" href="../../{book_route(module)}">Read §{row['section']} in the book ↗</a>
{work}
{local_example(command)}
<section class="evidence"><h2>What Lean proves</h2>
<dl><dt>Assumptions</dt><dd>{esc(row["conditions"])}</dd>{unit}
<dt>Limitations</dt><dd>{esc(row["exclusions"])}</dd></dl>
{proof_markup(row, decls, related, titles)}
<p class="caption">Source excerpts from this build. Open each definition or theorem to see the Lean code.</p></section>'''


def prepare_experiments(site: Path, base: str):
    rows = catalog()
    records = json.loads(SAMPLES.read_text())
    decls = json.loads(EVIDENCE.read_text())
    validate_replays(records, rows)
    validate_declarations(decls, rows)
    labs = {lab['id']: lab for lab in records}
    links = relations(rows)
    examples = commands(rows)
    titles = {row['id']: row['title'] for row in rows}
    modules = {section_id(m): m for m in canonical_sections()}
    folder = site / 'experiments'
    folder.mkdir(exist_ok=True)
    for asset in ASSETS:
        shutil.copy2(ROOT / 'docs/literate' / asset, site / asset)
    (folder / 'index.html').write_text(document('Algorithm experiments', listing(rows, labs), '', base))
    for row in rows:
        key = row['id']
        module = modules[row['section']]
        lab = labs.get(key)
        dest = folder / key
        dest.mkdir(exist_ok=True)
        related = [r for r in links if key in r['entries'].split()]
        content = detail(row, module, lab, decls, related, titles, examples.get(key))
        (dest / 'index.html').write_text(document(row['title'], content, key + '/', base))
        if lab:
            path = site / book_route(module) / 'index.html'
            path.write_text(insert_entry(path.read_text(), row))
    return len(rows) + 1
