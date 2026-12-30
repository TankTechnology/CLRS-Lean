#!/usr/bin/env python3
"""Check the executable catalog, export Lean evidence and replay the regressions."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))
from scripts.csv_contract import load_strict_dict_rows
from scripts.lean_source import module_source, strip_lean_comments_and_strings
from scripts.check_experiment_sections import NAME, AUDIT, FIELDS

DIRECTORY = ROOT / 'docs/experiments'
CATALOG = 'id section title run correctness cost unit conditions exclusions test'.split()
REQUIRED = set('insertion-sort merge-sort heap-sort quick-sort select randomized-select '
               'priority-queue dictionary btree-search lcs offline-cache stack counting-sort '
               'rod-cutting dijkstra bellman-ford johnson prim kruskal kmeans '
               'bfs dfs topological-sort scc floyd-warshall edmonds-karp hungarian kmp strassen lup'.split())
RUNNERS = ('experiment', 'graph', 'traversal', 'flow', 'strings', 'matrix')
RELATIONS = ['role', 'entries', 'declaration', 'claim']
EVIDENCE = DIRECTORY / 'declarations.json'
SAMPLES = DIRECTORY / 'replays.json'


def validate_catalog(rows, sections, root=ROOT):
    seen, runs = set(), set()
    for row in rows:
        key = row['id']
        if not re.fullmatch('[a-z][a-z0-9-]*', key) or key in seen or row['run'] in runs:
            raise ValueError(f'Invalid or duplicate catalog identity: {key}')
        seen.add(key)
        runs.add(row['run'])
        if row['section'] not in sections or any(
                not row[k].strip() for k in CATALOG if k not in ('cost', 'unit')):
            raise ValueError(f'{key}: missing scope or section')
        if bool(row['cost']) != bool(row['unit'].strip()):
            raise ValueError(f'{key}: a cost theorem needs a unit and vice versa')
        if not re.fullmatch(r'tests/Experiment[a-zA-Z]+\.lean', row['test']):
            raise ValueError(f'{key}: invalid regression path')
        source = strip_lean_comments_and_strings((root / row['test']).read_text())
        for col in ('run', 'correctness', 'cost'):
            name = row[col]
            if col == 'cost' and not name:
                continue
            if not NAME.fullmatch(name):
                raise ValueError(f'{key}: invalid name {name}')
            if col == 'run':
                # A mention in the trust assertions or an import is insufficient.
                examples = re.findall(r'(?ms)^example\b.*?(?=^\S|\Z)', source)
                if not any(re.search(re.escape(name) + r"(?![\w'.?!])", ex)
                           and re.search(r'\b(native_decide|decide)\b', ex) for ex in examples):
                    raise ValueError(f'{key}: missing concrete execution of {name}')
            elif not re.search(r'(?m)^#assert_axioms\s+' + re.escape(name) + r'\s*$', source):
                raise ValueError(f'{key}: no axiom check for {name}')
    if len({r['section'] for r in rows}) < 58 or sum(bool(r['cost']) for r in rows) < 60:
        raise ValueError('Expected 60 measured implementations across at least 58 sections')


def catalog():
    rows = load_strict_dict_rows(DIRECTORY / 'algorithms.csv', CATALOG)
    sections = {r['section'] for r in load_strict_dict_rows(ROOT / AUDIT, FIELDS)
                if r['mode'] != 'prose'}
    validate_catalog(rows, sections)
    return rows


def validate_replays(labs, rows):
    by_id = {r['id']: r for r in rows}
    ids = set()
    for lab in labs:
        key = lab['id']
        if key in ids or key not in by_id or not by_id[key]['cost']:
            raise ValueError(f'Unmeasured, duplicate or unknown experiment {key}')
        ids.add(key)
        names = set()
        if not lab['question'] or not lab['invariant'] or len(lab['cases']) < 2:
            raise ValueError(f'{key}: need a question, invariant and contrasting examples')
        for case in lab['cases']:
            if not case['name'] or case['name'] in names or not case['input'] or not case['output']:
                raise ValueError(f'{key}: missing or ambiguous case')
            names.add(case['name'])
            m = case['metric']
            if (any(type(m[k]) is not int or m[k] < 0 for k in ('count', 'limit'))
                    or type(m['exact']) is not bool or not m['unit'] or not m['formula']
                    or m['count'] > m['limit'] or (m['exact'] and m['count'] != m['limit'])):
                raise ValueError(f'{key}: invalid measured cost')
            if not case['frames'] or any(not f['label'] or not f['note']
                                         or not all(isinstance(c, str) for c in f['cells'])
                                         for f in case['frames']):
                raise ValueError(f'{key}: missing trace')
    if sum(len(lab['cases']) for lab in labs) < 80:
        raise ValueError('Expected at least 80 recorded inputs')
    if not REQUIRED <= ids:
        raise ValueError(f'Missing featured experiments: {sorted(REQUIRED - ids)}')


def relations(rows):
    data = load_strict_dict_rows(DIRECTORY / 'relations.csv', RELATIONS)
    validate_relations(data, {row['id'] for row in rows})
    sources = (strip_lean_comments_and_strings(test.read_text())
               for test in (ROOT / 'tests').glob('Experiment*.lean'))
    checked = set(re.findall(r'(?m)^#assert_axioms\s+(\S+)\s*$', '\n'.join(sources)))
    missing = {r['declaration'] for r in data} - checked
    if missing:
        raise ValueError(f'Missing axiom checks for related evidence: {sorted(missing)}')
    return data


def validate_relations(data, ids):
    seen = set()
    roles = {'Agreement', 'Soundness', 'Acceptance', 'Projection', 'Accounting', 'Distribution'}
    for r in data:
        name = r['declaration']
        entries = r['entries'].split()
        if (not NAME.fullmatch(name) or name in seen or not r['claim'].strip()
                or r['role'] not in roles or not entries or len(entries) != len(set(entries))
                or not set(entries) <= ids):
            raise ValueError(f'Invalid related evidence for {name}')
        seen.add(name)
    if sum(r['role'] == 'Agreement' for r in data) < 7:
        raise ValueError('Expected seven agreement theorems')
    for role in ['Soundness', 'Acceptance']:
        covered = {key for r in data if r['role'] == role for key in r['entries'].split()}
        if not {'dijkstra', 'matching', 'hungarian', 'edmonds-karp'} <= covered:
            raise ValueError(f'Missing certificate evidence for {role}')


def commands(rows):
    data = json.loads((DIRECTORY / 'commands.json').read_text())
    ids = {r['id'] for r in rows}
    if set(data) != set(RUNNERS):
        raise ValueError('Unexpected runner list')
    result = {}
    for runner, examples in data.items():
        for key, fields in examples.items():
            if key not in ids or key in result or not isinstance(fields, dict) or 'algorithm' in fields:
                raise ValueError(f'Invalid local example for {key}')
            payload = json.dumps(dict(algorithm=key, **fields), separators=(',', ':'))
            result[key] = (f'scripts/run_{runner}.lean', payload)
    if len(result) < 35 or not REQUIRED <= set(result):
        raise ValueError('Expected at least 35 local examples')
    return result


def check_command(item):
    key, (path, payload) = item
    proc = subprocess.run(['lake', 'env', 'lean', '--run', path], cwd=ROOT, input=payload,
                          text=True, capture_output=True, timeout=120)
    if proc.returncode:
        raise ValueError(f'{key} failed in {path}: {proc.stdout} {proc.stderr}')
    answer = json.loads(proc.stdout)
    if answer.get('status') != 'ok' or answer.get('algorithm') != key:
        raise ValueError(f'Unexpected answer for {key}: {answer}')
    if key in {'edmonds-karp', 'matching', 'hungarian', 'dijkstra', 'bellman-ford', 'dag-shortest'}:
        if answer.get('checked') is not True:
            raise ValueError(f'Rejected certificate for {key}')


def names(rows):
    return ({r[k] for r in rows for k in ('run', 'correctness', 'cost') if r[k]}
            | {r['declaration'] for r in relations(rows)})


def source_for(loc, root=ROOT):
    module = loc['module']
    if not re.fullmatch(r'CLRSLean(?:\.[a-zA-Z0-9_]+)+', module):
        raise ValueError(f'Invalid source module {module}')
    path = module_source(root, module)
    lines = path.read_text().splitlines()
    if not 1 <= loc['line'] <= loc['end'] <= len(lines):
        raise ValueError(f'Invalid source interval in {path}')
    return '\n'.join(lines[loc['line'] - 1:loc['end']])


def validate_declarations(decls, rows):
    if set(decls) != names(rows):
        raise ValueError('The declared evidence differs from the catalog')
    for name, loc in decls.items():
        text = source_for(loc)
        if hashlib.sha256(text.encode()).hexdigest() != loc['sha256']:
            raise ValueError(f'{name}: changed declaration text, regenerate the evidence')
    for row in rows:
        for key in ('correctness', 'cost'):
            if row[key] and row['run'] not in decls[row[key]]['entries']:
                raise ValueError(f'{row[key]} does not reference {row["run"]}')


def lean_source(rows):
    # Restrict injected tokens to validated Lean names. Check the elaborated
    # type, not the printed name or the presence of an import.
    aliases = '\n'.join(f'def compiledEntry{i} := @{row["run"]}' for i, row in enumerate(rows))
    links = ',\n'.join(f'(`{r["run"]}, `{r[k]})'
                        for r in rows for k in ('correctness', 'cost') if r[k])
    extra = ', '.join('`' + r['declaration'] for r in relations(rows))
    return '''import CLRSLean.Experiments
import Lean.DeclarationRange
open Lean
''' + aliases + '''
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let pairs : List (Name × Name) := [''' + links + ''']
  let extra : List Name := [''' + extra + ''']
  for name in extra do
    let some (.thmInfo _) := env.find? name | throwError "Expected a theorem {name}"
  for (fn, proof) in pairs do
    let some (.defnInfo _) := env.find? fn | throwError "Expected a definition {fn}"
    let some (.thmInfo t) := env.find? proof | throwError "Expected a theorem {proof}"
    unless t.type.getUsedConstants.contains fn do
      throwError "{fn} absent from the type of {proof}"
  let mut seen : NameSet := {}
  for name in pairs.flatMap (fun p => [p.1, p.2]) ++ extra do
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throwError "Missing {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner for {name}"
    let some r ← findDeclarationRanges? name | throwError "Missing range for {name}"
    let m := env.header.moduleNames[idx.toNat]!
    let loc := Json.mkObj [("module", toJson m.toString), ("line", toJson r.range.pos.line),
      ("end", toJson r.range.endPos.line), ("typeHash", toJson ci.type.hash.toNat)]
    IO.println ("DECL " ++ (toJson (name.toString, loc)).compress)
  IO.println ("LABS " ++ (toJson CLRS.Experiments.Replay.labs).compress)
'''


def export(rows):
    result = subprocess.run(['lake', 'env', 'lean', '-j2', '--stdin'], cwd=ROOT,
                            input=lean_source(rows), text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise ValueError("\n".join(l for l in result.stdout.splitlines()
                                   if not l.startswith(("LABS ", "DECL ")))[:6000])
    decls, labs = {}, []
    for line in result.stdout.splitlines():
        if line.startswith('DECL '):
            key, loc = json.loads(line[5:])
            loc['sha256'] = hashlib.sha256(source_for(loc).encode()).hexdigest()
            loc['entries'] = sorted({r['run'] for r in rows if key in (r['correctness'], r['cost'])})
            decls[key] = loc
        elif line.startswith('LABS '):
            labs = json.loads(line[5:])
    validate_declarations(decls, rows)
    validate_replays(labs, rows)
    return decls, labs


def check(write=False, lean=False):
    rows = catalog()
    examples = commands(rows)
    if lean or write:
        targets = ['CLRSLean.Experiments', 'CLRSLean.Audit.Axioms']
        if lean:
            targets.append('CLRSLean.FourthEdition')  # The section probe imports all chapters.
        subprocess.run(['lake', 'build', *targets],
                       cwd=ROOT, check=True)
        for path, payload in zip((EVIDENCE, SAMPLES), export(rows)):
            text = json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + '\n'
            if write:
                path.write_text(text)
            elif path.read_text() != text:
                raise ValueError(f'Stale {path.name}. Review the change and regenerate with --write.')
    labs = json.loads(SAMPLES.read_text())
    validate_replays(labs, rows)
    validate_declarations(json.loads(EVIDENCE.read_text()), rows)
    if lean:
        for test in sorted((ROOT / 'tests').glob('Experiment*.lean')):
            print('Checking', test.name, flush=True)
            subprocess.run(['lake', 'env', 'lean', '-j2', str(test)], cwd=ROOT, check=True)
        subprocess.run([sys.executable, 'scripts/check_experiment_sections.py', '--lean'],
                       cwd=ROOT, check=True)

        def check_runner(runner):
            subprocess.run([sys.executable, f'scripts/test_run_{runner}.py'], cwd=ROOT, check=True)

        # Bound peak memory when more than one invocation loads Mathlib.
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(check_runner, RUNNERS))
            list(pool.map(check_command, examples.items()))
    print(f'{len(rows)} executable algorithms, {sum(bool(r["cost"]) for r in rows)} measured, '
          f'{len(examples)} local modes, {len(labs)} replays with {sum(len(l["cases"]) for l in labs)} inputs.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='recompute exports and run Lean regressions')
    parser.add_argument('--write', action='store_true', help='regenerate checked evidence and examples')
    try:
        check(**vars(parser.parse_args()))
    except (ValueError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc)) from exc
