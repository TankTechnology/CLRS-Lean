"""Negative cases for review decisions using the live, locally validated inputs."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import check_theorem_roles as audit


class ReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.decisions = audit.unique(audit.load_strict_dict_rows(audit.ROLES, audit.FIELDS),
                                     "declaration")
        cls.inputs = audit.inputs()
        cls.anchor = next(n for n, r in cls.inputs[2].items() if r["id"] == "insertion-lines")
        cls.child = next(n for n, r in cls.decisions.items() if r["role"] == "dependency")

    def reject(self, name, reason, **updates):
        changed = self.decisions | {name: self.decisions[name] | updates}
        with self.assertRaisesRegex(ValueError, reason):
            audit.validate(changed, *self.inputs)

    def test_wrong_chapter_and_changed_proposition(self):
        self.reject(self.anchor, "chapter", chapter="35")
        self.reject(self.anchor, "statement", type_hash="0")
        nonselected = next(n for n, r in self.decisions.items()
                           if r["inventory"] == "supplemental")
        self.reject(nonselected, "Reopen", type_hash="0")

    def test_orphan_and_anonymous_deferral(self):
        self.reject(self.child, "Orphaned", evidence="missing-parent")
        self.reject(self.child, "Unknown role", role="later")

    def test_missing_duplicate_and_same_suffix(self):
        name = self.anchor
        record = self.decisions[name]
        with self.assertRaisesRegex(ValueError, "duplicate"):
            audit.unique([record, record], "declaration")
        remaining = self.decisions.copy()
        del remaining[name]
        with self.assertRaisesRegex(ValueError, "missing"):
            audit.validate(remaining, *self.inputs)
        alias = "CLRS.Unrelated." + name.split(".")[-1]
        remaining[alias] = record | {"declaration": alias}
        with self.assertRaisesRegex(ValueError, "unexpected"):
            audit.validate(remaining, *self.inputs)

    def test_weakened_cost_or_changed_assumptions(self):
        scopes, targets, contracts, notes = self.inputs
        for field, value in [("cost", "Charge one operation per sort."),
                             ("assumptions", "All lists are sorted.")]:
            changed = contracts | {self.anchor: contracts[self.anchor] | {field: value}}
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "Reopen"):
                audit.validate(self.decisions, scopes, targets, changed, notes)

    def test_reopen_changed_scope_or_regression(self):
        scopes, targets, contracts, notes = self.inputs
        with self.assertRaisesRegex(ValueError, "Reopen"):
            audit.validate(self.decisions, scopes | {"9.3": "Count pivots only."},
                           targets, contracts, notes)
        read = audit.test_input
        file = "tests/" + contracts[self.anchor]["regression"]

        def substitute(path):
            return ("changed", read(path)[1]) if path == file else read(path)

        with patch.object(audit, "test_input", substitute), self.assertRaisesRegex(ValueError, "Reopen"):
            audit.validate(self.decisions, *self.inputs)


if __name__ == "__main__":
    unittest.main()
