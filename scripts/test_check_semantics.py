#!/usr/bin/env python3
"""Exercise semantic drift detection without loading Lean."""

from __future__ import annotations

from contextlib import redirect_stdout
import csv
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))
from scripts import check_semantics as audit
from scripts.check_semantics import differences, parse_scan, read_reviews, signals


class SemanticReviewTests(unittest.TestCase):
    def test_inventory_rejects_extra_columns_before_inspecting_theorems(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "docs").mkdir()
            (root / "docs/clrs-theorems.csv").write_text(
                "section_no,declaration,module,line,type_hash\n2.2,CLRS.a,M,1,42,extra\n"
            )
            with self.assertRaisesRegex(ValueError, "unexpected extra fields"):
                audit.inventory_rows(root)

    def test_metadata_needs_no_reader_or_lean(self):
        # Start with a fresh import cache, even when reader tests ran first.
        program = """
import sys
for name in ("proof_index", "literate_navigation", "reader_layout", "reader_implementation"):
    sys.modules["scripts." + name] = None
from scripts import check_semantics
sys.argv = ["check_semantics", "--metadata-only"]
raise SystemExit(check_semantics.main())
"""
        result = subprocess.run([sys.executable, "-c", program], cwd=ROOT,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("typed contracts", result.stdout)

    def test_scan_preserves_inventory_order_and_sorts_only_supplements(self):
        # Trust includes A already. Its insertion order must not move it ahead
        # of Z, which is the first declaration of this type in the inventory.
        targets = {name: {"chapter": 2} for name in ("D", "A", "B")}
        rows = [dict(declaration=name, section_no="2.2", module="M", line="1", type_hash="9")
                for name in ("Z", "A")]
        names = ["Z", "A", "B", "D"]
        entries = {name: audit.Entry(name, "M", "Eq", "distinct", 0, "", "theorem")
                   for name in names}
        with (patch.object(sys, "argv", ["check_semantics"]),
              patch.object(audit, "load_contracts", return_value=(targets, {})),
              patch.object(audit, "inventory_rows", return_value=rows) as read,
              patch.object(audit, "read_reviews", return_value={}),
              patch.object(audit, "inspect", return_value=entries) as scan,
              redirect_stdout(StringIO())):
            self.assertEqual(audit.main(), 0)
        read.assert_called_once()
        scan.assert_called_once_with(names)
        self.assertEqual(targets["A"]["inventory"]["line"], 1)

    def test_report_preserves_review_order_and_uses_inventory_section(self):
        targets = {"A": {"chapter": 2}, "B": {"chapter": 2, "inventory": {"section": "2.3"}}}
        notes = {"B": {"id": "merge", "section": "2.2", "regression": "Chapter_02_Test.lean"}}
        entries = parse_scan(["A", "B"], StringIO(
            "A\tM\tEq\tdistinct\t1\t\ttheorem\n"
            "B\tM\tEq\tdefeq\t0\tA\ttheorem\n"))
        reviews = {("B", "same-type", "A"): ("alias", "Compatibility name."),
                   ("B", "defeq", "Eq"): ("definition", "Definition, unfolded.")}
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.csv"
            audit.write_report(report, targets, notes, entries, reviews)
            with report.open(encoding="utf-8", newline="") as stream:
                first, second = csv.DictReader(stream)
        self.assertEqual(first["review"], "")
        self.assertEqual(second["section"], "2.3")
        self.assertEqual(second["contract"], "merge")
        self.assertEqual(second["regression"], "Chapter_02_Test.lean")
        self.assertEqual(second["review"], "Compatibility name. Definition, unfolded.")

    def test_same_type_and_equal_sides_are_independent(self):
        scan = parse_scan(["A", "B", "C", "D"], StringIO(
            "A\tM\tEq\tdistinct\t1\t\ttheorem\n"
            "B\tM\tEq\tdefeq\t0\tA\ttheorem\n"
            "C\tM\tPredicate\tother\t2\t\ttheorem\n"
            "D\tM\tData\tother\t0\t\tdefinition\n"))
        observed = signals(scan)
        self.assertEqual(observed, {("B", "defeq", "Eq"), ("B", "same-type", "A")})
        self.assertEqual(differences(observed, observed), [])
        errors = differences(observed, {("B", "defeq", "Iff"), ("B", "same-type", "C")})
        self.assertEqual(sum(e.startswith("Unreviewed") for e in errors), 2)
        self.assertEqual(sum(e.startswith("Stale") for e in errors), 2)

    def test_incomplete_and_ambiguous_output_fails(self):
        row = "A\tM\tEq\tdefeq\t0\t\ttheorem\n"
        for names, text in [([], ""), (["A", "B"], row), (["A"], row + row),
                            (["A"], "truncated"), (["A"], row.replace("defeq", "unknown")),
                            (["A"], row.replace("\t\ttheorem", "\tB\ttheorem"))]:
            with self.subTest(names=names, text=text), self.assertRaises(ValueError):
                parse_scan(names, StringIO(text))

    def test_alias_must_reference_the_first_theorem_of_its_type(self):
        a = "A\tM\tEq\tdistinct\t0\t\ttheorem\n"
        b = "B\tM\tEq\tdistinct\t0\tA\ttheorem\n"
        c = "C\tM\tEq\tdistinct\t0\tB\ttheorem\n"
        with self.assertRaisesRegex(ValueError, "alias"):
            parse_scan(["A", "B"], StringIO(a.replace("theorem", "definition") + b))
        with self.assertRaisesRegex(ValueError, "alias"):
            parse_scan(["A", "B", "C"], StringIO(a + b + c))
        for row in (a.replace("\tM\t", "\t\t"), a.replace("\t0\t", "\t-1\t")):
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "Incomplete"):
                parse_scan(["A"], StringIO(row))

    def test_review_needs_a_known_name_category_and_reason(self):
        header = "declaration,signal,detail,category,review\n"
        good = "B,same-type,A,alias,Compatibility name.\n"
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "notes.csv"
            path.write_text(header + good)
            self.assertIn(("B", "same-type", "A"), read_reviews(path, {"A", "B"}))
            for row in (good * 2, good.replace(",A,", ",B,"), good.replace(",A,", ",Z,"),
                        good.replace("Compatibility name.", ""), good.replace("alias", "model"),
                        good.replace("same-type", "other"), "A,defeq,Eq,unknown,Reason.\n"):
                path.write_text(header + row)
                with self.subTest(row=row), self.assertRaises(ValueError):
                    read_reviews(path, {"A", "B"})


if __name__ == "__main__":
    unittest.main()
