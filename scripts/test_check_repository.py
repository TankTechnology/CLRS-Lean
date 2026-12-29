import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import check_repository
from check_repository import strip_markdown_fenced_code


class LeanSourceTest(unittest.TestCase):
    def test_nested_comments_and_continued_strings_keep_source_locations(self):
        source = (
            '/- prose /- nested -/\n theorem hidden -/\n'
            '#check "a quote \\" followed by a continuation\\\n  sorry"\n'
            'theorem visible : True := by trivial -- admit\n'
        )
        code = check_repository.strip_lean_comments_and_strings(source)
        self.assertEqual(len(code), len(source))
        self.assertEqual([i for i, c in enumerate(source) if c == "\n"],
                         [i for i, c in enumerate(code) if c == "\n"])
        self.assertEqual(code.split(), "#check theorem visible : True := by trivial".split())

    def test_unclosed_nested_comment_does_not_hide_the_rest_of_the_file(self):
        with self.assertRaisesRegex(SystemExit, "Unclosed Lean block comment"):
            check_repository.strip_lean_comments_and_strings("/- open /- nested -/\nsorry")


class StripMarkdownFencedCodeTest(unittest.TestCase):
    def test_ignores_links_in_backtick_fences(self) -> None:
        text = """[real](real.md)\n```markdown\n[example](missing.md)\n```\n"""

        stripped = strip_markdown_fenced_code(text)

        self.assertIn("[real](real.md)", stripped)
        self.assertNotIn("[example](missing.md)", stripped)
        self.assertEqual(text.count("\n"), stripped.count("\n"))


class LeanTrustPolicyTest(unittest.TestCase):
    def test_native_evaluation_is_excluded_from_library_proofs(self) -> None:
        with TemporaryDirectory() as directory, patch.object(check_repository, "ROOT", Path(directory)):
            source = Path(directory) / "src" / "CLRSLean.lean"
            tests = Path(directory) / "tests" / "Smoke.lean"
            source.parent.mkdir()
            tests.parent.mkdir()
            tests.write_text("example : True := by native_decide\n", encoding="utf-8")
            source.write_text('-- native_decide\n#check "native_decide"\n', encoding="utf-8")
            check_repository.check_lean_placeholders()
            with source.open("a", encoding="utf-8") as handle:
                handle.write("example : True := by native_decide\n")
            with self.assertRaisesRegex(SystemExit, "src/CLRSLean.lean:3: native_decide"):
                check_repository.check_lean_placeholders()


class GeneratedDocumentationCheckTest(unittest.TestCase):
    def test_repository_checks_generated_readme(self) -> None:
        self.assertTrue(hasattr(check_repository, "CHECK_COMMANDS"))
        self.assertIn(
            ("scripts/check_progress_csv.py", "--check-dashboard"),
            check_repository.CHECK_COMMANDS,
        )
        self.assertIn(
            ("scripts/gen_readme_table.py", "--check"),
            check_repository.CHECK_COMMANDS,
        )

    def test_repository_runs_site_consistency_regressions(self) -> None:
        self.assertIn(
            ("scripts/test_check_site_consistency.py",),
            check_repository.CHECK_COMMANDS,
        )

    def test_repository_runs_trust_gate_regressions(self) -> None:
        self.assertIn(
            ("scripts/test_check_v1_trust_gate.py",),
            check_repository.CHECK_COMMANDS,
        )

    def test_ignores_links_in_tilde_fences(self) -> None:
        text = """~~~text\n[example](missing.md)\n~~~~\n[real](real.md)\n"""

        stripped = strip_markdown_fenced_code(text)

        self.assertNotIn("[example](missing.md)", stripped)
        self.assertIn("[real](real.md)", stripped)
        self.assertEqual(text.count("\n"), stripped.count("\n"))


if __name__ == "__main__":
    unittest.main()
