"""Checks for the public trust declaration and typed contract index."""
import csv
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import proof_contracts, proof_index as index
from scripts.check_lean_tests import CASES


class ProofIndexTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def test_contract_helpers_are_shared_with_the_audit(self):
        for name in ("ROOT", "SECTION", "TRUST", "load_contracts", "add_inventory", "section_id"):
            with self.subTest(name=name):
                self.assertIs(getattr(index, name), getattr(proof_contracts, name))
        self.assertEqual(index.section_id("CLRSLean.FourthEdition.Chapter_02.Section_02_3_Test"),
                         "2.3")

    def test_public_contracts(self):
        targets, notes = index.load_contracts()
        self.assertEqual({v['chapter'] for v in targets.values()}, set(range(2, 36)))
        self.assertTrue(set(CASES) <= {v['regression'] for v in notes.values()})
        self.assertTrue({'partition-pivot', 'dag-cycles', 'insertion-lines', 'component-filter'}
                        <= {v['id'] for v in notes.values()})
        index.add_inventory(targets)
        self.assertIn('inventory', targets['CLRS.Chapter02.insertionSort_perm'])
        self.assertEqual(targets['CLRS.Chapter02.insertionSort_perm']['inventory']['section'], '2.1')
        with self.assertRaisesRegex(ValueError, 'Duplicate'):
            index.add_inventory(targets)

    def copy_inputs(self):
        shutil.copytree(index.ROOT / 'tests/Trust', self.root / 'tests/Trust')
        for case in {v['regression'] for v in index.load_contracts()[1].values()} - {''}:
            shutil.copy(index.ROOT / 'tests' / case, self.root / 'tests')
        folder = self.root / 'docs/literate'
        folder.mkdir(parents=True)
        return Path(shutil.copy(index.ROOT / 'docs/literate/proof-contracts.csv', folder))

    def test_reject_duplicate_id(self):
        path = self.copy_inputs()
        with path.open() as f:
            reader = csv.reader(f)
            next(reader)
            row = next(reader)
        with path.open('a') as f:
            csv.writer(f).writerow(row)
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            index.load_contracts(self.root)

    def test_name_and_comment_are_insufficient(self):
        self.copy_inputs()
        path = self.root / 'tests/Trust/Chapter_02.lean'
        name = 'CLRS.Chapter02.mergeSortWithCost_comparisons_le_work'
        text = path.read_text().replace('  ' + name + ' xs', '  -- ' + name + ' xs')
        path.write_text(text)
        with self.assertRaisesRegex(ValueError, 'missing typed contract'):
            index.load_contracts(self.root)

    def test_contract_needs_linked_regression(self):
        path = self.copy_inputs()
        path.write_text(path.read_text().replace('Chapter_13_PointerRotations.lean', ''))
        with self.assertRaisesRegex(ValueError, 'Missing regression'):
            index.load_contracts(self.root)

    def test_check_only_and_similar_names_do_not_exercise_the_declaration(self):
        self.copy_inputs()
        case = self.root / 'tests' / 'Chapter_02_LineCost_Interface.lean'
        name = 'CLRS.Chapter02.insertionSortRunningTime_eq_textbook_sum'
        case.write_text(f'#check {name}\n-- {name}\nexample := {name}_other\n')
        with self.assertRaisesRegex(ValueError, 'missing use of'):
            index.load_contracts(self.root)

    def test_inferred_example_does_not_pin_a_result_type(self):
        self.copy_inputs()
        case = self.root / 'tests/Trust/Chapter_02.lean'
        name = 'CLRS.Chapter02.insertionSort_perm'
        text = case.read_text().replace('  ' + name + ' xs', '  insertionSort_perm xs')
        case.write_text(text + f'\nexample (xs : List Nat) := {name} xs\n')
        with self.assertRaisesRegex(ValueError, 'missing typed contract for ' + name):
            index.load_contracts(self.root)

    def test_same_named_declarations_need_the_right_namespace(self):
        self.copy_inputs()
        for file, old, new in [
            ('14_IntervalExecution', 'OBST.Execution.executePlan_correct',
             'MatrixChainExecution.executePlan_correct'),
            ('32_CachedExecution', 'RKExecution.execute_correct', 'DFAExecution.execute_correct'),
            ('32_CachedExecution', 'DFAExecution.execute_correct', 'execute_correct'),
            ('35_VertexCoverLP', 'VertexCoverLP.execute_correct', 'RKExecution.execute_correct'),
        ]:
            case = self.root / 'tests' / f'Chapter_{file}.lean'
            text = case.read_text()
            with self.subTest(file=file, old=old):
                case.write_text(text.replace(old, new))
                with self.assertRaisesRegex(ValueError, 'missing use of .*' + old):
                    index.load_contracts(self.root)
            case.write_text(text)

    def test_regression_must_belong_to_its_chapter(self):
        path = self.copy_inputs()
        original = path.read_text()
        for target in ('Chapter_14_LCSTabulation.lean', '../Chapter_13_PointerRotations.lean',
                       'Chapter_13_Missing.lean'):
            path.write_text(original.replace('Chapter_13_PointerRotations.lean', target))
            with self.subTest(target=target), self.assertRaisesRegex(ValueError, 'Unknown regression'):
                index.load_contracts(self.root)

    def test_exact_rendered_target_and_section(self):
        module = 'CLRSLean.FourthEdition.Chapter_02.Section_02_2_Analysis'
        page = self.root / index.module_route(module) / 'index.html'
        page.parent.mkdir(parents=True)
        page.write_text('<span class="const token" data-binding="const-CLRS.x?" id="actual">x?</span>'
                        '<span id="embed--CLRS___x" class="const token">x</span>')
        targets = {n: dict(chapter=2, declaration=n, test='test') for n in ('CLRS.x', 'CLRS.x?')}
        rows = index.collect_entries(self.root, [module], targets, {})
        self.assertEqual(len(rows), 2)
        self.assertTrue(rows[0]['links']['2.2'].endswith('#embed--CLRS___x'))
        self.assertTrue(rows[1]['links']['2.2'].endswith('#actual'))
        self.assertIn('§2.2', index.render_index(rows))
        with self.assertRaisesRegex(ValueError, 'expected section'):
            index.collect_entries(self.root, [module], targets, {'CLRS.x': {'section': '2.3'}})
        page.write_text('<a href="#actual">CLRS.x?</a>')
        with self.assertRaisesRegex(ValueError, 'Missing rendered proof'):
            index.collect_entries(self.root, [module], targets, {})

    def test_stripped_question_mark_name_requires_unique_anchor_in_inventory_section(self):
        module = 'CLRSLean.FourthEdition.Chapter_02.Section_02_2_Analysis'
        page = self.root / index.module_route(module) / 'index.html'
        page.parent.mkdir(parents=True)
        markup = '<span class="const token" id="src--CLRS___min____ok">min?_ok</span>'
        page.write_text(markup)
        name = 'CLRS.min?_ok'
        target = dict(chapter=2, declaration=name, inventory=dict(section='2.2'))
        targets = {name: target}
        rows = index.collect_entries(self.root, [module], targets, {})
        self.assertTrue(rows[0]['links']['2.2'].endswith('#src--CLRS___min____ok'))
        target['inventory']['section'] = '2.1'
        with self.assertRaisesRegex(ValueError, 'expected section'):
            index.collect_entries(self.root, [module], targets, {})
        page.write_text(markup * 2)
        with self.assertRaisesRegex(ValueError, 'Duplicate rendered'):
            index.collect_entries(self.root, [module], targets, {})

    def test_status_and_toc_link_to_one_static_index(self):
        page = self.root / 'CLRSLean/Status/index.html'
        page.parent.mkdir(parents=True)
        page.write_text('<section class="code-content"><h1>Status</h1>Original scope</section>'
                        '<nav class="page-toc"><ul></ul></nav>')
        entries = [dict(chapter=2, declaration='CLRS.x', links={'2.2': 'Section/#x'},
                        contract=None, test='test')]
        with patch.object(index, 'collect_entries', return_value=entries):
            index.add_proof_index(self.root, [])
        text = page.read_text()
        self.assertIn('Original scope', text)
        self.assertEqual(text.count('href="CLRSLean/Status/#proof-index"'), 2)
        self.assertEqual(text.count('id="proof-index"'), 1)
        self.assertIn('href="Section/#x"', text)
        self.assertTrue((self.root / 'proof-index.json').is_file())


if __name__ == '__main__':
    unittest.main()
