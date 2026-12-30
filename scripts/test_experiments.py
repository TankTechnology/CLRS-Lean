"""Regression tests for evidence selection, cost semantics and HTML generation."""
from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import json
import sys
import unittest

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import check_experiments as checks
from scripts import experiment_pages as pages


class Experiments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = checks.catalog()
        cls.labs = json.loads(checks.SAMPLES.read_text())
        cls.declarations = json.loads(checks.EVIDENCE.read_text())
        cls.sections = {r['section'] for r in cls.rows}

    def test_export(self):
        checks.validate_replays(self.labs, self.rows)
        checks.validate_declarations(self.declarations, self.rows)
        self.assertLessEqual(checks.REQUIRED, {lab['id'] for lab in self.labs})
        self.assertGreaterEqual(sum(len(lab['cases']) for lab in self.labs), 42)

    def test_cannot_pad_catalog_with_aliases(self):
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            checks.validate_catalog(self.rows + [dict(self.rows[0], id='other')], self.sections)

    def test_wrong_test_file(self):
        rows = deepcopy(self.rows)
        rows[0]['test'] = 'tests/ExperimentsGraph.lean'
        with self.assertRaisesRegex(ValueError, 'execution'):
            checks.validate_catalog(rows, self.sections)

    def test_missing_unit(self):
        rows = deepcopy(self.rows)
        rows[0]['unit'] = ''
        with self.assertRaisesRegex(ValueError, 'unit'):
            checks.validate_catalog(rows, self.sections)

    def test_wrong_proof(self):
        evidence = deepcopy(self.declarations)
        evidence[self.rows[0]['cost']]['entries'] = [self.rows[1]['run']]
        with self.assertRaisesRegex(ValueError, 'does not reference'):
            checks.validate_declarations(evidence, self.rows)

    def test_stale_excerpt(self):
        evidence = deepcopy(self.declarations)
        evidence[self.rows[0]['run']]['line'] -= 1
        with self.assertRaisesRegex(ValueError, 'changed declaration'):
            checks.validate_declarations(evidence, self.rows)

    def test_impossible_or_mislabelled_cost(self):
        for changes in [{'count': 10000}, {'count': -1}, {'count': True}, {'exact': True}]:
            labs = deepcopy(self.labs)
            labs[0]['cases'][0]['metric'].update(changes)
            with self.assertRaisesRegex(ValueError, 'measured cost'):
                checks.validate_replays(labs, self.rows)

    def test_dropped_frames(self):
        labs = deepcopy(self.labs)
        labs[0]['cases'][0]['frames'] = []
        with self.assertRaisesRegex(ValueError, 'trace'):
            checks.validate_replays(labs, self.rows)

    def test_escaped_html(self):
        case = deepcopy(self.labs[0]['cases'][0])
        case['frames'][0]['cells'] = ['<em>not markup</em>']
        self.assertIn('&lt;em&gt;', pages.sample_markup(case, 1, 'insertion-sort'))
        with self.assertRaisesRegex(ValueError, 'Unknown graph edge'):
            pages.graph_figure('Vertices 0…1 · 0 → 1 (1) <script>', {}, 'mark')

    def test_entry_is_outside_heading(self):
        text = pages.insert_entry('<main><h1>Book</h1></main>', self.rows[0])
        self.assertIn('</h1><a class="clrs-replay" href="experiments/insertion-sort/">', text)

    def test_negative_cycle_and_same_input_comparisons(self):
        cases = {lab['id']: lab['cases'] for lab in self.labs}
        self.assertEqual([s['metric']['count'] for s in cases['randomized-select']], [13, 21])
        self.assertEqual(cases['select'][1]['metric']['count'], 173)
        self.assertEqual(cases['select'][1]['metric']['limit'], 3120)
        self.assertEqual(cases['bellman-ford'][0]['output'], 'Distances [0, ∞]')
        self.assertIn('negative cycle', cases['bellman-ford'][1]['output'])
        self.assertIn('Negative cycle', cases['johnson'][0]['output'])
        self.assertEqual(cases['johnson'][0]['metric']['count'], 9)


if __name__ == '__main__':
    unittest.main()
