#!/usr/bin/env python3
"""Reconcile the independent print index with the project and contract ledgers."""

from __future__ import annotations

import csv
import hashlib
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SUPPLEMENTS = {'24.4', '24.5'}
# Hash only the manually checked (section, opening page) transcription. A
# refreshed source needs a conscious bibliographic review, independent of Lean.
LOCATION_DIGEST = 'c250f3d27122723565efd9fa366d3fed633b6cc2c8c8755da7b3ff50f1825abf'


def rows(path):
    with path.open(encoding='utf-8', newline='') as handle:
        return list(csv.DictReader(handle))


def check(root=ROOT):
    docs = root / 'docs'
    printed = rows(docs / 'audits/printed-sections.csv')
    edition = rows(docs / 'clrs-fourth-edition-map.csv')
    ledger = rows(docs / 'experiments/sections.csv')
    contracts = rows(docs / 'literate/proof-contracts.csv')
    inventory = rows(docs / 'clrs-theorems.csv')
    ids = [r['section'] for r in printed]
    locations = ''.join(f"{r['section']} {r['page']}\n" for r in printed)
    if hashlib.sha256(locations.encode()).hexdigest() != LOCATION_DIGEST:
        raise ValueError('Printed section or page changed. Recheck the independent contents scan.')
    project = [r['section_no'] for r in edition if not r['section_no'].startswith('online:')]
    if ([s for s in project if s not in SUPPLEMENTS] != ids
            or Counter(project) != Counter(ids + sorted(SUPPLEMENTS))
            or [r['section'] for r in ledger] != project):
        raise ValueError('Edition map must contain the printed sections plus two local supplements.')
    config = (root / 'literate.toml').read_text(encoding='utf-8')
    for r in edition:
        if r['section_no'] in SUPPLEMENTS:
            title = next((line for line in config.splitlines()
                          if line.startswith(f'title = "{r["section_no"]}. ') and 'Supplement' in line), '')
            if not r['coverage_note'].startswith('Supplement with local ID ') or not title:
                raise ValueError(f"{r['section_no']} needs a visible supplement label.")
    owners = {r['id']: r['section'] for r in contracts}
    by_id = {r['section']: r for r in ledger}
    for row in printed:
        key, example = row['section'], row['representative']
        item = by_id[key]
        if not row['review_question'].strip() or (example, row['evidence']) != (item['contract'], item['mode']):
            raise ValueError(f'{key} needs a renewed scope review.')
        if (key in ('1.1', '1.2')) != (not example) or (example and owners.get(example) != key):
            raise ValueError(f'{key} has no matching printed-section contract.')
    counts = Counter(r['section_no'] for r in inventory)
    if set(counts) != set(project) - {'1.1', '1.2'}:
        raise ValueError('Unexpected selected-theorem ownership.')
    if (sum(counts[k] for k in ids), counts['24.4'], counts['24.5']) != (1677, 5, 7):
        raise ValueError('Update the published printed/supplemental theorem split.')
    if (len(contracts), sum(r['section'] in SUPPLEMENTS for r in contracts)) != (368, 5):
        raise ValueError('Update the printed/supplemental contract split.')
    if Counter(r['evidence'] for r in printed) != dict(executable=74, model=29, theorem=30, prose=2):
        raise ValueError('Update the printed-section evidence summary.')


if __name__ == '__main__':
    check()
    print('Printed contents OK (135 sections, two local supplements, 1677 + 12 selected entries).')
