#!/usr/bin/env python3
"""Exercise CI and optional Lean test selections without invoking Lean."""

import io
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

import check_lean_tests as runner


class LeanRegressionTests(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        root_patch = patch.object(runner, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)

    def touch_tests(self, *names: str) -> None:
        for name in names:
            path = self.root / "tests" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.touch()

    def listed(self, *args: str) -> list[str]:
        output = io.StringIO()
        with redirect_stdout(output):
            self.assertEqual(runner.main([*args, "--list"]), 0)
        return output.getvalue().splitlines()

    def test_default_cases_and_manual_ci(self) -> None:
        cases = [
            "Chapter_13_PointerRotations.lean",
            "Chapter_14_LCSTabulation.lean",
            "Chapter_17_IntervalInsertion.lean",
            "Chapter_27_CacheValidity.lean",
        ]
        self.touch_tests(*cases)
        self.assertEqual(self.listed(), ["tests/" + name for name in cases])
        ci = Path(__file__).resolve().parents[1] / ".github/workflows/lean_action_ci.yml"
        steps = ci.read_text(encoding="utf-8").split("      - ")
        for script in ("check_v1_trust_gate.py", "check_lean_tests.py"):
            command = f"run: python3 scripts/{script}\n"
            self.assertTrue(any(command in step and "if:" not in step for step in steps), script)
        self.assertTrue(any(
            "if: inputs.interfaces" in step and
            "run: python3 scripts/check_lean_tests.py --interfaces" in step
            for step in steps
        ))

    def test_selects_nested_fourth_edition_and_online_tests(self) -> None:
        self.touch_tests(
            "Chapter_04/Example.lean", "Chapter_04_Interface.lean",
            "FourthEdition_Chapter_04_Interface.lean", "Online_Chapter_33_Interface.lean",
            "Trust/Chapter_04.lean",
        )
        self.assertEqual(self.listed("--chapter", "4"), [
            "tests/Chapter_04/Example.lean", "tests/Chapter_04_Interface.lean",
            "tests/FourthEdition_Chapter_04_Interface.lean",
        ])
        self.assertEqual(self.listed("--chapter", "33"), ["tests/Online_Chapter_33_Interface.lean"])
        self.assertEqual(len(self.listed("--all")), 4)

    def test_shards_cover_interfaces_exactly_once(self) -> None:
        self.touch_tests("Chapter_04/Example.lean", "Chapter_04_Interface.lean",
                         "FourthEdition_Chapter_04_Interface.lean", "Example_Interface.lean")
        full = self.listed("--interfaces")
        self.assertEqual(len(full), 3)
        first = self.listed("--interfaces", "--shard", "1/2")
        second = self.listed("--interfaces", "--shard", "2/2")
        self.assertEqual(sorted(first + second), full)

    def test_missing_cases_empty_selection_and_bad_shards_fail(self) -> None:
        self.touch_tests("Chapter_04_Interface.lean")
        for args in ([], ["--chapter", "7"], ["--all", "--shard", "0/1"],
                     ["--all", "--shard", "1/2"], ["--all", "--shard", "x"]):
            with self.subTest(args=args), redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                runner.main([*args, "--list"])

    def test_lean_failure_stops_the_run(self) -> None:
        self.touch_tests("Chapter_04_Interface.lean", "Chapter_08_Interface.lean")
        with patch.object(runner.subprocess, "run") as run:
            run.return_value.returncode = 7
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                self.assertEqual(runner.main(["--all"]), 7)
            run.assert_called_once_with(
                ["lake", "lean", "tests/Chapter_04_Interface.lean"], cwd=self.root, check=False
            )


if __name__ == "__main__":
    unittest.main()
