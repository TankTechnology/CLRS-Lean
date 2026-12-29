#!/usr/bin/env python3
"""Check the fast verification command with a fake Lake executable."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check.sh"
MODULE = "CLRSLean.FourthEdition.Chapter_02.Section_02_1_Insertion_Sort"
SOURCE = "src/CLRSLean/FourthEdition/Chapter_02/Section_02_1_Insertion_Sort.lean"


class CheckScriptTest(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name)
        lake = self.home / "lake"
        lake.write_text('#!/bin/sh\nprintf "%s\\n" "$@" > "$HOME/args"\nexit 7\n')
        lake.chmod(0o755)

    def invoke(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            [str(SCRIPT), *args], cwd=self.home, capture_output=True, text=True,
            env={**os.environ, "HOME": str(self.home), "PATH": f"{self.home}:/bin:/usr/bin"},
        )

    def assert_command(self, args: list[str], expected: list[str]) -> None:
        result = self.invoke(*args)
        self.assertEqual(result.returncode, 7, result.stderr)
        self.assertEqual((self.home / "args").read_text().splitlines(), expected)

    def test_paths_and_modules_resolve_to_the_same_source_and_target(self) -> None:
        for target in (
            SOURCE, "./" + SOURCE, str(ROOT / SOURCE), SOURCE.removeprefix("src/"), MODULE,
            "FourthEdition/Chapter_02/Section_02_1_Insertion_Sort",
        ):
            with self.subTest(target=target):
                self.assert_command([target], ["lean", SOURCE])
                self.assert_command(["--build", target], ["build", MODULE])

    def test_root_and_legacy_imports(self) -> None:
        self.assert_command(["--build"], ["build", "CLRSLean"])
        self.assert_command(["--build", "src/CLRSLean.lean"], ["build", "CLRSLean"])
        self.assert_command(["Chapter_02"], ["lean", "src/CLRSLean/Chapter_02.lean"])
        self.assert_command(["--old", MODULE], ["--old", "build", MODULE])
        self.assert_command(["--rehash"], ["--rehash", "build", "CLRSLean"])
        self.assert_command(["--cold"], ["--reconfigure", "build", "CLRSLean"])

    def test_test_file_stays_outside_library(self) -> None:
        test = "tests/Chapter_02_Interface.lean"
        self.assert_command([test], ["lean", test])

    def test_invalid_requests_do_not_invoke_lake(self) -> None:
        for args in (
            [], ["--unknown"], [MODULE, MODULE], ["CLRSLean.Missing"],
            ["--build", "tests/Chapter_02_Interface.lean"],
        ):
            with self.subTest(args=args):
                self.assertNotEqual(self.invoke(*args).returncode, 0)
                self.assertFalse((self.home / "args").exists())


if __name__ == "__main__":
    unittest.main()
