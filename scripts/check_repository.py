#!/usr/bin/env python3
"""Run fast repository-wide metadata, documentation, and policy checks."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]

CHECK_COMMANDS = [
    ("scripts/check_english_only.py",),
    ("scripts/check_edition_map.py",),
    ("scripts/test_check_edition_map.py",),
    ("scripts/check_progress_csv.py", "--check-dashboard"),
    ("scripts/test_check_progress_csv.py",),
    ("scripts/test_reader_pages.py",),
    ("scripts/check_status_claims.py",),
    ("scripts/test_check_status_claims.py",),
    ("scripts/check_book_coverage.py",),
    ("scripts/test_check_book_coverage.py",),
    ("scripts/gen_readme_table.py", "--check"),
    ("scripts/test_gen_readme_table.py",),
    ("scripts/check_site_consistency.py",),
    ("scripts/test_check_site_consistency.py",),
    ("scripts/test_check_v1_trust_gate.py",),
    ("scripts/test_check_sh.py",),
    ("scripts/test_check_lean_tests.py",),
    ("scripts/check_semantics.py", "--metadata-only"),
    ("scripts/test_check_semantics.py",),
    ("scripts/test_check_repository.py",),
    ("scripts/test_literate_config.py",),
    ("scripts/test_literate_navigation.py",),
    ("scripts/test_inline_chapter_sections.py",),
    ("scripts/test_reader_implementation.py",),
    ("scripts/test_proof_index.py",),
    ("scripts/test_check_reader_site.py",),
    ("scripts/test_audit_reader_book.py",),
    ("scripts/test_reader_layout.py",),
    ("scripts/test_book_presentation.py",),
    ("scripts/test_optimize_literate_html.py",),
    ("scripts/test_check_literate_rendering.py",),
    ("scripts/test_prepare_literate_site.py",),
    ("scripts/test_plan_literate_shards.py",),
    ("scripts/test_merge_literate_shards.py",),
    ("scripts/test_prepare_literate_module_map.py",),
    ("scripts/test_render_literate_shard.py",),
    ("scripts/test_workflow_policy.py",),
    ("scripts/test_site_deploy.py",),
    ("scripts/test_check_english_only.py",),
]


def run_script(path: str, *args: str) -> None:
    command = (path, *args)
    print(f"==> {' '.join(command)}", flush=True)
    subprocess.run([sys.executable, *command], cwd=ROOT, check=True)


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments and string contents while preserving token spacing."""
    output: list[str] = []
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < len(text):
        pair = text[i : i + 2]

        if in_line_comment:
            if text[i] == "\n":
                in_line_comment = False
                output.append("\n")
            else:
                output.append(" ")
            i += 1
            continue

        if block_depth:
            if pair == "/-":
                block_depth += 1
                output.extend("  ")
                i += 2
            elif pair == "-/":
                block_depth -= 1
                output.extend("  ")
                i += 2
            else:
                output.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue

        if in_string:
            if text[i] == "\\" and i + 1 < len(text):
                output.extend("  ")
                i += 2
            elif text[i] == '"':
                in_string = False
                output.append(" ")
                i += 1
            else:
                output.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue

        if pair == "--":
            in_line_comment = True
            output.extend("  ")
            i += 2
        elif pair == "/-":
            block_depth = 1
            output.extend("  ")
            i += 2
        elif text[i] == '"':
            in_string = True
            output.append(" ")
            i += 1
        else:
            output.append(text[i])
            i += 1

    if block_depth:
        raise SystemExit("Unclosed Lean block comment encountered during placeholder scan")
    return "".join(output)


def check_lean_placeholders() -> None:
    print("==> Lean placeholder policy", flush=True)
    errors: list[str] = []
    for source_root in (ROOT / "src", ROOT / "tests"):
        # Standalone smoke tests may evaluate native code. Library proofs must
        # remain checkable with the standard axioms alone.
        tokens = "sorry|admit|axiom"
        if source_root == ROOT / "src":
            tokens += "|native_decide"
        pattern = re.compile(rf"\b({tokens})\b")
        for path in sorted(source_root.rglob("*.lean")):
            code = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
            for match in pattern.finditer(code):
                line = code.count("\n", 0, match.start()) + 1
                errors.append(f"{path.relative_to(ROOT)}:{line}: {match.group(1)}")
    if errors:
        raise SystemExit("Lean placeholders found:\n  " + "\n  ".join(errors))
    print("Lean placeholder policy OK")


def strip_markdown_fenced_code(text: str) -> str:
    """Blank fenced code blocks while preserving line numbers and offsets."""
    output: list[str] = []
    fence_char: str | None = None
    fence_length = 0

    for line in text.splitlines(keepends=True):
        marker = re.match(r"^[ \t]{0,3}(`{3,}|~{3,})", line)
        if fence_char is None:
            if marker is not None:
                fence_char = marker.group(1)[0]
                fence_length = len(marker.group(1))
                output.append("\n" if line.endswith("\n") else "")
            else:
                output.append(line)
            continue

        closing = re.match(
            rf"^[ \t]{{0,3}}{re.escape(fence_char)}{{{fence_length},}}[ \t]*(?:\n)?$",
            line,
        )
        if closing is not None:
            fence_char = None
            fence_length = 0
        output.append("\n" if line.endswith("\n") else "")

    return "".join(output)


def check_markdown_links() -> None:
    print("==> Markdown local links", flush=True)
    link_pattern = re.compile(r"(?<!!)\[[^\]]+\]\(([^)]+)\)")
    markdown_files = [ROOT / "README.md", *sorted((ROOT / "docs").rglob("*.md"))]
    errors: list[str] = []

    for path in markdown_files:
        text = path.read_text(encoding="utf-8")
        link_text = strip_markdown_fenced_code(text)
        for match in link_pattern.finditer(link_text):
            target = match.group(1).strip()
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            target_path = target.split("#", 1)[0]
            if not target_path:
                continue
            resolved = (path.parent / target_path).resolve()
            if not resolved.exists():
                line = text.count("\n", 0, match.start()) + 1
                errors.append(f"{path.relative_to(ROOT)}:{line}: {target}")

    if errors:
        raise SystemExit("Broken Markdown links found:\n  " + "\n  ".join(errors))
    print("Markdown local links OK")


def main() -> int:
    for command in CHECK_COMMANDS:
        run_script(*command)
    check_lean_placeholders()
    check_markdown_links()
    print("Repository checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
