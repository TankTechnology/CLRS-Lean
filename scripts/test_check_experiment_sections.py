"""Regression tests for section coverage, evidence and compiler probes."""

from pathlib import Path
import sys
import unittest

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import check_experiment_sections as audit


class SectionAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = audit.load_strict_dict_rows(audit.ROOT / audit.AUDIT, audit.FIELDS)
        cls.edition, cls.theorem_sections, cls.contracts = audit.evidence()

    def check(self, rows):
        audit.validate(rows, self.edition, self.theorem_sections, self.contracts)

    def changed(self, section, **changes):
        return [dict(r, **changes) if r["section"] == section else r for r in self.rows]

    def test_audit_matches_live_book(self):
        self.check(self.rows)
        self.assertEqual(len(self.theorem_sections), 135)
        self.assertEqual(len(self.rows), 137)

    def test_duplicate_cannot_hide_a_missing_row(self):
        for rows in (self.rows[1:], self.rows[:-1] + [self.rows[-2]], self.rows[::-1]):
            with self.assertRaisesRegex(ValueError, "edition order"):
                self.check(rows)

    def test_missing_theorem_coverage(self):
        with self.assertRaisesRegex(ValueError, "Section coverage"):
            audit.validate(self.rows, self.edition, self.theorem_sections - {"9.3"}, self.contracts)

    def test_prose_cannot_advertise_an_executable(self):
        with self.assertRaisesRegex(ValueError, "prose only"):
            self.check(self.changed("1.1", mode="executable", entry="CLRS.Chapter02.insertionSort"))

    def test_contract_drift(self):
        for change, reason in [
            (dict(contract="merge-work"), "misplaced"),
            (dict(cost="Elapsed seconds"), "inputs or cost"),
            (dict(inputs="Every input"), "inputs or cost"),
            (dict(limits="  "), "limits"),
            (dict(title="Wrong"), "title"),
        ]:
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, reason):
                self.check(self.changed("9.3", **change))

    def test_execution_requires_a_valid_entry(self):
        for change, reason in [
            (dict(mode="unreviewed"), "mode"),
            (dict(mode="theorem"), "mode"),
            (dict(entry=""), "entry"),
            (dict(entry="CLRS.A\n#check Nat"), "name"),
        ]:
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, reason):
                self.check(self.changed("2.1", **change))

    def test_probe_pairs_real_theorems_and_entries(self):
        source = audit.lean_source(self.rows, self.contracts)
        self.assertIn('("2.1", `CLRS.Chapter02.insertionSort_sorted, `CLRS.Chapter02.insertionSort)', source)
        self.assertIn('("3.1", `CLRS.Chapter03.isBigTheta_iff_clrs, Name.anonymous)', source)
        self.assertIn("def auditSection_2_1 := @CLRS.Chapter02.insertionSort", source)
        self.assertNotIn("def auditSection_22_3 ", source)
        self.assertNotIn('("1.1",', source)
        self.assertEqual(source.count("def auditSection_"),
                         sum(r["mode"] == "executable" for r in self.rows))


if __name__ == "__main__":
    unittest.main()
