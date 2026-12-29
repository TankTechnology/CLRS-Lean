"""Negative fixtures for the closed fourth-edition review ledger."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import check_section_reviews as audit


class SectionReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = audit.load_strict_dict_rows(audit.ROOT / audit.WORKLIST, audit.FIELDS)
        cls.edition = audit.load_map(audit.ROOT)
        cls.targets, cls.contracts = audit.load_contracts()
        audit.add_inventory(cls.targets)

    def check_rows(self, rows, contracts=None):
        audit.validate(rows, self.edition, self.targets,
                       self.contracts if contracts is None else contracts)

    def test_duplicate_and_missing_sections(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            self.check_rows(self.rows + [self.rows[0]])
        with self.assertRaisesRegex(ValueError, "Missing section"):
            self.check_rows(self.rows[1:])

    def test_main_text_evidence(self):
        for changes, reason in [
            (dict(declaration="CLRS.Absent", evidence="CLRS.Absent is missing."), "declaration"),
            (dict(status="scoped"), "verified"),
            (dict(evidence=""), "verified"),
            (dict(proof_track="Flow"), "track"),
            (dict(baseline_contracts="unrelated"), "contract"),
        ]:
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, reason):
                self.check_rows([dict(r, **changes) if r["section"] == "7.3" else r
                                 for r in self.rows])

    def test_main_text_requires_existing_test(self):
        rows = [dict(r, evidence=r["declaration"] + ". See tests/Absent.lean.")
                if r["section"] == "7.3" else r for r in self.rows]
        with self.assertRaisesRegex(ValueError, "Lean test"):
            self.check_rows(rows)

    def test_scoped_requires_source(self):
        for evidence in ("Verified.", "See CLRSLean.FourthEdition.Chapter_01."):
            rows = [dict(r, evidence=evidence) if r["section"] == "1.2" else r
                    for r in self.rows]
            with self.subTest(evidence=evidence), self.assertRaisesRegex(ValueError, "scope"):
                self.check_rows(rows)

    def test_section_test_requires_more_than_inspection(self):
        with patch.object(Path, "read_text", return_value="-- example\n#check Nat.succ\n"):
            with self.assertRaisesRegex(ValueError, "no regression"):
                self.check_rows(self.rows)

    def test_track_contract_cannot_be_removed(self):
        contracts = {k: v for k, v in self.contracts.items() if v["id"] != "flow-searches"}
        with self.assertRaisesRegex(ValueError, "proof track"):
            self.check_rows(self.rows, contracts)

    def test_missing_chapter_contracts(self):
        contracts = {k: v for k, v in self.contracts.items() if not v["section"].startswith("8.")}
        with self.assertRaisesRegex(ValueError, "chapter contracts"):
            self.check_rows(self.rows, contracts)

    def check_coverage(self, contracts):
        audit.validate_contract_coverage(self.edition, self.targets, contracts)

    def test_an_extra_contract_cannot_mask_a_missing_section(self):
        # Keep the registry size constant even as the section gains contracts.
        count = sum(r["section"] == "3.2" for r in self.contracts.values())
        spares = [name for name, t in self.targets.items() if name not in self.contracts
                  and t.get("inventory", {}).get("section") == "3.3"]
        self.assertGreaterEqual(len(spares), count)
        contracts = dict(self.contracts)
        for i, name in enumerate(spares[:count]):
            contracts[name] = dict(id=f"additional-{i}", section="3.3", declaration=name)
        self.check_coverage(contracts)
        contracts = {k: v for k, v in contracts.items() if v["section"] != "3.2"}
        self.assertEqual(len(contracts), len(self.contracts))
        with self.assertRaisesRegex(ValueError, r"Missing contract sections: .*3\.2"):
            self.check_coverage(contracts)

    def test_rejects_extra_sections(self):
        with self.assertRaisesRegex(ValueError, r"Unexpected contract sections: .*1\.2"):
            self.check_coverage({**self.contracts, "CLRS.extra": dict(id="extra", section="1.2")})

    def test_original_and_companion_triples_are_required_even_if_section_survives(self):
        for key in ("insertion-maximum", "naive-completeness"):
            contracts = {k: v for k, v in self.contracts.items() if v["id"] != key}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "triples: .*" + key):
                self.check_coverage(contracts)

    def test_shared_matrix_declarations_cannot_switch_owners(self):
        contracts = self.contracts.copy()
        a = "CLRS.Chapter24.MatrixExecution.fasterOn_shortest"
        b = "CLRS.Chapter24.MatrixExecution.cycleFloydOn_shortest"
        contracts[a] = dict(self.contracts[b], declaration=a)
        contracts[b] = dict(self.contracts[a], declaration=b)
        with self.assertRaisesRegex(ValueError, "triples: .*squaring-distances"):
            self.check_coverage(contracts)

    def test_inventory_section_is_binding_even_within_a_chapter(self):
        name = "CLRS.Chapter02.insertionSort_perm"
        contracts = {**self.contracts, name: dict(self.contracts[name], section="2.2")}
        with self.assertRaisesRegex(ValueError, r"belongs to 2\.1"):
            self.check_coverage(contracts)

    def test_duplicate_primary_in_plan(self):
        read = audit.load_strict_dict_rows

        def duplicate(path, fields):
            rows = read(path, fields)
            if path.name == "candidates.csv":
                next(r for r in rows if r["role"] == "companion")["role"] = "primary"
            return rows

        with patch.object(audit, "load_strict_dict_rows", side_effect=duplicate):
            with self.assertRaisesRegex(ValueError, "one primary"):
                self.check_coverage(self.contracts)


if __name__ == "__main__":
    unittest.main()
