#!/usr/bin/env python3
"""Exercise semantic drift detection without loading Lean."""

from __future__ import annotations

from io import StringIO
from pathlib import Path
import tempfile
import unittest

from check_semantics import differences, parse_scan, read_reviews, signals


class SemanticReviewTests(unittest.TestCase):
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
