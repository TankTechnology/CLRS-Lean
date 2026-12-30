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
        self.assertGreaterEqual(sum(len(lab['cases']) for lab in self.labs), 80)

    def test_related_evidence_and_examples(self):
        links = checks.relations(self.rows)
        self.assertTrue(all(r['declaration'] in self.declarations for r in links))
        self.assertGreaterEqual(len(checks.commands(self.rows)), 35)
        self.assertIn('Proved state projection', pages.provenance(links))
        self.assertIn('Explanatory summary', pages.provenance([]))
        for bad in (dict(links[0], entries='unknown'), dict(links[0], declaration='bad input')):
            with self.assertRaisesRegex(ValueError, 'Invalid related evidence'):
                checks.validate_relations([bad] + links[1:], {r['id'] for r in self.rows})
        with self.assertRaisesRegex(ValueError, 'certificate'):
            checks.validate_relations([r for r in links if r['role'] != 'Acceptance'],
                                      {r['id'] for r in self.rows})

    def test_comparison_and_projection_scope(self):
        related = checks.relations(self.rows)
        scope = {r['declaration'].removeprefix('CLRS.Experiments.'): set(r['entries'].split())
                 for r in related if r['role'] in ('Projection', 'Agreement')}
        expected = {
            'selection_agrees': {'select', 'randomized-select'},
            'Traversal.prim_kruskal': {'prim', 'kruskal'},
            'Traversal.dijkstra_bellmanFord': {'dijkstra', 'bellman-ford'},
            'Traversal.johnson_floyd': {'johnson', 'floyd-warshall'},
            'Bipartite.direct_agrees': {'matching'},
            'Strings.agree': {'naive-search', 'rabin-karp', 'dfa-search', 'kmp', 'suffix-search'},
            'Linear.products_agree': {'classical-product', 'strassen'},
            'Graph.dijkstraRun_frames': {'dijkstra'},
            'Graph.BF.frames_refine': {'bellman-ford'},
            'Strings.kmp_state': {'kmp'},
            'Lloyd.execute_spec': {'kmeans'},
            'Linear.factor_valid': {'lup'},
            'Traversal.Floyd.frames': {'floyd-warshall'},
        }
        for name, ids in expected.items():
            self.assertEqual(scope.get(name), ids, name)

    def test_missing_coverage(self):
        with self.assertRaisesRegex(ValueError, 'measured implementations'):
            checks.validate_catalog(self.rows[:-1], self.sections)
        sparse = [dict(lab, cases=lab['cases'][:2]) for lab in self.labs]
        with self.assertRaisesRegex(ValueError, '80 recorded inputs'):
            checks.validate_replays(sparse, self.rows)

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
