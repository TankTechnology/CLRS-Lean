"""Proof dependency checks with synthetic local graphs and no Lean process."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import check_contract_uses as audit


class ContractUseTests(unittest.TestCase):
    def test_only_real_examples_are_named_and_line_numbers_are_preserved(self):
        hidden = ('/- nested /- block -/\nexample : False -/\n'
                  '-- example : False\n#check "continued\\\nexample : False"\n')
        source = hidden + "  example : True := trivial\n"
        transformed, lines = audit.instrument(source)
        self.assertEqual(lines, {6})
        self.assertEqual(transformed,
                         hidden + "  private theorem contractProofAt6 : True := trivial\n")
        with self.assertRaisesRegex(ValueError, "no regression examples"):
            audit.instrument(hidden + "#check Target.proof\n")
        with self.assertRaisesRegex(ValueError, "reserved"):
            audit.instrument("theorem contractProofAt2 : True := trivial")

    def test_only_targeted_proofs_are_instrumented_in_mixed_files(self):
        source = "example : Nat := 1\nexample : True := trivial\n"
        copy, lines = audit.instrument(source, {2})
        self.assertEqual(lines, {2})
        self.assertIn("example : Nat := 1", copy)
        with self.assertRaisesRegex(ValueError, "missing recorded"):
            audit.instrument(source, {2, 3})

    def test_filter_checks_all_targets_in_a_changed_file(self):
        records = {"A": {"regression": "One.lean"}, "B": {"regression": "One.lean"},
                   "C": {"regression": "Two.lean"}}
        self.assertEqual(set(audit.select_contracts(records, ["tests/One.lean"])), {"A", "B"})
        self.assertEqual(audit.select_contracts(records, None), records)
        with self.assertRaisesRegex(ValueError, "Unregistered"):
            audit.select_contracts(records, ["One.lean", "Missing.lean"])

    def test_exact_direct_and_transitive_paths(self):
        graph = [["_private.C.0.contractProofAt7", "thm", "A.correct", "helper"],
                 ["helper", "thm", "B.correct"]]
        paths = audit.proof_paths(graph, {7}, {"A.correct", "B.correct"})
        self.assertEqual(paths["A.correct"], (7, "_private.C.0.contractProofAt7 -> A.correct"))
        self.assertEqual(paths["B.correct"],
                         (7, "_private.C.0.contractProofAt7 -> helper -> B.correct"))

    def test_unreachable_theorem_and_same_short_name_are_insufficient(self):
        graph = [["contractProofAt2", "thm", "A.correct", "cycle"],
                 ["cycle", "def", "cycle"], ["unused", "thm", "B.correct"]]
        with self.assertRaisesRegex(ValueError, "no proof path to B.correct"):
            audit.proof_paths(graph, {2}, {"A.correct", "B.correct"})

    def test_missing_and_malformed_proof_data_fail(self):
        body = ["contractProofAt1", "thm", "Goal"]
        for graph in [None, [], [body, body], [body, []], [body, ["helper", "def", None]],
                      [body + ["missing"]], [["contractProofAt1", "def", "Goal"]],
                      [["contractProofAt2", "thm", "Goal"]], [body, ["Goal", "thm"]]]:
            with self.subTest(graph=graph), self.assertRaises(ValueError):
                audit.proof_paths(graph, {1}, {"Goal"})

    @patch.object(audit.subprocess, "run")
    def test_compiler_failure_or_missing_probe_file_cannot_pass(self, run):
        with TemporaryDirectory() as directory:
            path = Path(directory) / "Sample.lean"
            path.write_text("example : True := trivial", encoding="utf-8")
            run.return_value.stdout = '[["contractProofAt1","thm","Goal"]]'
            for code in (1, 0):
                run.return_value.returncode = code
                with self.subTest(code=code), self.assertRaisesRegex(ValueError, "Sample.lean"):
                    audit.check_file(path, {"Goal"})


if __name__ == "__main__":
    unittest.main()
