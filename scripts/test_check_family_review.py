"""Negative tests for family decisions and regression links."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import check_family_review as review


class ReviewTests(unittest.TestCase):
    def setUp(self):
        self.roles = {
            "A.f": dict(section="1.1", evidence="1.1/a", review_hash="first"),
            "B.f": dict(section="1.1", evidence="1.1/b", review_hash="second"),
        }
        self.prior = {"B.f": "command@tests/T.lean:2"}
        self.source = "import Lean\nexample : True := by\n  exact A.f\n"
        self.rows = [
            dict(section="1.1", family="1.1/a", declaration="A.f", decision="tested",
                 boundary="Empty input retains the initial value.", prior_mention="-", example_line="2"),
            dict(section="1.1", family="1.1/b", declaration="B.f", decision="support",
                 boundary="The step lemma assumes a nonempty input.",
                 prior_mention=self.prior["B.f"], example_line="-"),
        ]
        for row in self.rows:
            row["review_hash"] = review.review_key(row, self.roles[row["declaration"]], self.source)

    def validate(self):
        return review.validate(self.rows, self.roles, self.prior, self.source)

    def test_namespaces_distinguish_same_basename(self):
        self.assertEqual(self.validate(), {"A.f": 2})

    def test_missing_and_duplicate_reviews(self):
        row = self.rows.pop()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.validate()
        self.rows.extend([row, row])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.validate()

    def test_moved_family(self):
        self.rows[0]["family"] = "1.1/b"
        with self.assertRaisesRegex(ValueError, "Moved family"):
            self.validate()

    def test_updated_role_hash(self):
        self.roles["B.f"]["review_hash"] = "changed-type-or-scope"
        with self.assertRaisesRegex(ValueError, "Reopen"):
            self.validate()

    def test_unknown_or_reassigned_decision(self):
        self.rows[1]["decision"] = "accepted"
        with self.assertRaisesRegex(ValueError, "Unknown decision"):
            self.validate()
        self.rows[1]["decision"] = "model"
        with self.assertRaisesRegex(ValueError, "Reopen"):
            self.validate()

    def test_copied_rationale(self):
        self.rows[1]["boundary"] = self.rows[0]["boundary"].upper()
        with self.assertRaisesRegex(ValueError, "repeated boundary"):
            self.validate()

    def test_prior_reference_change(self):
        self.prior.clear()
        with self.assertRaisesRegex(ValueError, "test mention"):
            self.validate()

    def test_edited_or_moved_proof(self):
        self.source += "-- changed\n"
        with self.assertRaisesRegex(ValueError, "Reopen"):
            self.validate()
        self.source = "\n" + self.source
        with self.assertRaisesRegex(ValueError, "Changed boundary example"):
            self.validate()

    def test_reject_unbacked_tested_status(self):
        self.rows[1].update(decision="tested", example_line="2")
        with self.assertRaisesRegex(ValueError, "Changed boundary example"):
            self.validate()

    def test_commands_comments_and_strings_are_not_examples(self):
        source = '#check A.f\nexample : True := by\n  trivial /- B.f -/\n#eval "A.f"\n'
        self.assertEqual(review.examples(source, self.roles), {})

    def test_prior_reference_prefers_code_and_exact_names(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "T.lean"
            path.write_text('#check A.f\n#eval "B.f"\n-- B.f\nexact A.f\nexact C.B.f\n',
                            encoding="utf-8")
            self.assertEqual(review.mentions([path], self.roles, root), {"A.f": "code@T.lean:4"})

    def test_priority_clients_need_both_proof_and_axiom_checks(self):
        rows = [dict(declaration="A.f", decision="priority"), self.rows[1]]
        assertion = "#assert_axioms A.f\n"
        proof = "example : True := A.f\n"
        self.assertEqual(review.priority_examples(rows, assertion + proof), {"A.f": 2})
        with self.assertRaisesRegex(ValueError, "Priority axiom checks"):
            review.priority_examples(rows, proof)
        with self.assertRaisesRegex(ValueError, "Priority examples"):
            review.priority_examples(rows, assertion + "example : True := trivial -- A.f\n")
        with self.assertRaisesRegex(ValueError, "kernel-checked"):
            review.priority_examples(rows, assertion + proof + "example : True := by native_decide")

    def test_compiled_reference_in_another_body(self):
        with patch.object(review, "check_file", return_value={"A.f": (4, "other -> A.f")}):
            with self.assertRaisesRegex(ValueError, "compiled proof path"):
                review.verify_paths({"A.f": 2})


if __name__ == "__main__":
    unittest.main()
