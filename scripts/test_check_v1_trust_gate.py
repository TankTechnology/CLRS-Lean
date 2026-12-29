#!/usr/bin/env python3
"""Unit tests for the project and chapter trust-gate runner."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_v1_trust_gate as gate
from check_v1_trust_gate import TrustGateError, run_audits, validate_chapter_files


def write_chapter(root: Path, chapter: int) -> Path:
    trust_dir = root / "tests" / "Trust"
    trust_dir.mkdir(parents=True, exist_ok=True)
    path = trust_dir / f"Chapter_{chapter:02d}.lean"
    path.write_text("example : True := by trivial\n", encoding="utf-8")
    return path


class ChapterFileValidationTest(unittest.TestCase):
    def test_requires_online_geometry_alongside_chapter_33(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            chapter = write_chapter(root, 33)
            online = chapter.with_name("Online_Chapter_33.lean")
            with self.assertRaisesRegex(TrustGateError, r"Online_Chapter_33\.lean"):
                validate_chapter_files(root, 33, 33)
            online.touch()
            self.assertEqual(validate_chapter_files(root, 33, 33), [chapter, online])

    def test_rejects_missing_chapter_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_chapter(root, 1)

            with self.assertRaisesRegex(TrustGateError, r"Chapter_02\.lean"):
                validate_chapter_files(root, 1, 2)

    def test_rejects_unexpected_chapter_filename(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_chapter(root, 1)
            bad = root / "tests" / "Trust" / "Chapter_1.lean"
            bad.write_text("example : True := by trivial\n", encoding="utf-8")

            with self.assertRaisesRegex(TrustGateError, r"Chapter_1\.lean"):
                validate_chapter_files(root, 1, 1)

    def test_returns_chapters_in_deterministic_numeric_order(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for chapter in (3, 1, 2):
                write_chapter(root, chapter)

            files = validate_chapter_files(root, 1, 3)

            self.assertEqual(
                [path.name for path in files],
                ["Chapter_01.lean", "Chapter_02.lean", "Chapter_03.lean"],
            )


class LeanInvocationTest(unittest.TestCase):
    def test_propagates_lean_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            chapter = write_chapter(root, 1)
            (root / "tests" / "Trust" / "AxiomAudit.lean").write_text(
                "example : True := by trivial\n", encoding="utf-8"
            )
            calls: list[tuple[str, ...]] = []

            def fail_chapter(command: list[str], _root: Path) -> int:
                calls.append(tuple(command))
                return 9 if command[-1] == str(chapter.relative_to(root)) else 0

            with self.assertRaisesRegex(TrustGateError, r"Chapter_01\.lean.*exit 9"):
                run_audits(root, [chapter], all_theorems=False, command_runner=fail_chapter)

            self.assertEqual(calls[-1][-1], "tests/Trust/Chapter_01.lean")

    def test_full_gate_fails_on_project_audit_and_cleans_up(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            chapter = write_chapter(root, 1)
            chapter.with_name("AxiomAudit.lean").touch()
            for name in ("CLRSLean", "CLRSLean/Audit/Axioms", "CLRSLean/Research/Unlinked"):
                path = root / "src" / f"{name}.lean"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()

            def fail_scan(command: list[str], cwd: Path) -> int:
                if command[:2] != ["lake", "lean"]:
                    return 0
                self.assertEqual((cwd / command[-1]).read_text(encoding="utf-8"), (
                    "import CLRSLean\n"
                    "import CLRSLean.Audit.Axioms\n"
                    "import CLRSLean.Research.Unlinked\n\n"
                    "set_option maxHeartbeats 0 in\n"
                    "#assert_project_axioms 3\n"
                ))
                return 7

            with self.assertRaisesRegex(TrustGateError, r"ProjectAxioms\.lean.*exit 7"):
                run_audits(root, [chapter], command_runner=fail_scan)
            self.assertEqual(list(root.glob("clrs_axioms_*")), [])

    def test_rejects_empty_and_unscannable_sources(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(TrustGateError, "requires CLRSLean"):
                gate.project_audit_source(root)
            (root / "src").mkdir()
            for name in ("Other.lean", "CLRSLean.Unlinked.lean"):
                with self.subTest(name=name):
                    path = root / "src" / name
                    path.touch()
                    with self.assertRaisesRegex(TrustGateError, "cannot audit source"):
                        gate.project_audit_source(root)
                    path.unlink()

    def test_default_runs_both_checks_and_focused_flags_select_one(self) -> None:
        with patch.object(gate, "run_audits") as run, patch("builtins.print"):
            self.assertEqual(gate.main([]), 0)
            run.assert_called_with(gate.ROOT, validate_chapter_files(gate.ROOT, 1, 35),
                                   all_theorems=True)
            self.assertEqual(gate.main(["--all-theorems"]), 0)
            run.assert_called_with(gate.ROOT, [], all_theorems=True)
            self.assertEqual(gate.main(["--chapters", "33-33"]), 0)
            run.assert_called_with(gate.ROOT, validate_chapter_files(gate.ROOT, 33, 33),
                                   all_theorems=False)

    def test_compiled_inventory_is_mandatory_after_library_audit(self) -> None:
        def fail_inventory(command, root):
            return 1 if command[-1] == "tests/Trust/TheoremInventory.lean" else 0

        with self.assertRaisesRegex(TrustGateError, "TheoremInventory.lean"):
            run_audits(gate.ROOT, [], command_runner=fail_inventory)

    def test_full_audit_requires_semantic_review_after_inventory(self) -> None:
        seen = []

        def fail_review(command, root):
            seen.append(command[-1])
            return int(command[-1] == "scripts/check_semantics.py")

        with self.assertRaisesRegex(TrustGateError, "check_semantics.py"):
            run_audits(gate.ROOT, [], command_runner=fail_review)
        self.assertEqual(seen[-3:], ["tests/Trust/TheoremInventory.lean",
                                    "tests/Trust/RoleInventory.lean",
                                    "scripts/check_semantics.py"])


if __name__ == "__main__":
    unittest.main()
