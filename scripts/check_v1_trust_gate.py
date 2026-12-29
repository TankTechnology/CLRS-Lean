#!/usr/bin/env python3
"""Audit every project theorem and elaborate the v1 chapter trust files.

Use ``--all-theorems`` for the project audit alone, or ``--chapters LOW-HIGH``
for chapter tests alone. Ranges containing Chapter 33 include online geometry.
"""

from __future__ import annotations

import argparse
import re
import shlex
import subprocess
import sys
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TRUST_DIR = Path("tests") / "Trust"
CHAPTER_NAME_RE = re.compile(r"Chapter_(\d{2})\.lean")
CHAPTER_RANGE_RE = re.compile(r"(\d+)-(\d+)")
MODULE_COMPONENT_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")

CommandRunner = Callable[[list[str], Path], int]


class TrustGateError(RuntimeError):
    """A structural or Lean elaboration failure in the trust gate."""


def parse_chapter_range(raw: str) -> tuple[int, int]:
    """Parse and validate an inclusive chapter range."""
    match = CHAPTER_RANGE_RE.fullmatch(raw)
    if match is None:
        raise TrustGateError(f"invalid chapter range {raw!r}; expected LOW-HIGH")
    low, high = (int(part) for part in match.groups())
    if not 1 <= low <= high <= 35:
        raise TrustGateError(
            f"invalid chapter range {raw!r}; require 1 <= LOW <= HIGH <= 35"
        )
    return low, high


def validate_chapter_files(root: Path, low: int, high: int) -> list[Path]:
    """Require exactly named files for ``low..high`` and return numeric order."""
    if not 1 <= low <= high <= 35:
        raise TrustGateError("chapter bounds must satisfy 1 <= low <= high <= 35")

    trust_dir = root / TRUST_DIR
    if not trust_dir.is_dir():
        raise TrustGateError(f"missing trust directory: {TRUST_DIR}")

    for path in sorted(trust_dir.glob("Chapter_*.lean")):
        match = CHAPTER_NAME_RE.fullmatch(path.name)
        if match is None or not 1 <= int(match.group(1)) <= 35:
            raise TrustGateError(f"unexpected chapter filename: {path.name}")

    expected: list[Path] = []
    for chapter in range(low, high + 1):
        expected.append(trust_dir / f"Chapter_{chapter:02d}.lean")
        if chapter == 33:
            expected.append(trust_dir / "Online_Chapter_33.lean")
    missing = [path.name for path in expected if not path.is_file()]
    if missing:
        raise TrustGateError(f"missing chapter trust files: {', '.join(missing)}")
    return expected


def _run_command(command: list[str], root: Path) -> int:
    return subprocess.run(command, cwd=root, check=False).returncode


def project_audit_source(root: Path) -> str:
    """Import every source explicitly, including files outside the root import closure."""
    src = root / "src"
    modules = []
    for path in src.rglob("*.lean"):
        parts = path.relative_to(src).with_suffix("").parts
        if parts[0] != "CLRSLean" or not all(MODULE_COMPONENT_RE.fullmatch(p) for p in parts):
            raise TrustGateError(f"cannot audit source as a CLRSLean module: {path.relative_to(root)}")
        modules.append(".".join(parts))
    if "CLRSLean" not in modules or "CLRSLean.Audit.Axioms" not in modules:
        raise TrustGateError("project audit requires CLRSLean and CLRSLean.Audit.Axioms in src/")

    # Ordinary imports load private declarations too. Limit the heartbeat
    # override to this one command, whose work grows with the entire library.
    imports = "".join(f"import {module}\n" for module in sorted(modules))
    return f"{imports}\nset_option maxHeartbeats 0 in\n#assert_project_axioms {len(modules)}\n"


def run_audits(
    root: Path,
    chapter_files: Sequence[Path],
    *,
    all_theorems: bool = True,
    command_runner: CommandRunner = _run_command,
) -> None:
    """Check the audit commands, requested project scan and chapter tests."""
    axiom_audit = root / TRUST_DIR / "AxiomAudit.lean"
    if not axiom_audit.is_file():
        raise TrustGateError(f"missing command audit: {axiom_audit.relative_to(root)}")

    def run(command: list[str]) -> None:
        print(f"==> {shlex.join(command)}", flush=True)
        returncode = command_runner(command, root)
        if returncode != 0:
            target = command[-1]
            raise TrustGateError(f"trust command failed for {target} with exit {returncode}")

    run(["lake", "build", "CLRSLean.Audit.Axioms"])
    run(["lake", "env", "lean", str(axiom_audit.relative_to(root))])
    if all_theorems:
        with tempfile.TemporaryDirectory(dir=root, prefix="clrs_axioms_") as tmp:
            audit = Path(tmp) / "ProjectAxioms.lean"
            audit.write_text(project_audit_source(root), encoding="utf-8")
            run(["lake", "lean", str(audit.relative_to(root))])
        run(["lake", "env", "lean", "tests/Trust/TheoremInventory.lean"])
        run(["lake", "env", "lean", "tests/Trust/RoleInventory.lean"])
        run([sys.executable, "scripts/check_semantics.py"])
    for path in chapter_files:
        run(["lake", "env", "lean", str(path.relative_to(root))])


def parse_args(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--chapters",
        metavar="LOW-HIGH",
        help="only check this inclusive chapter band",
    )
    group.add_argument(
        "--all-theorems",
        action="store_true",
        help="only run the project-wide axiom audit",
    )
    return parser.parse_args(argv)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        low, high = parse_chapter_range(args.chapters) if args.chapters is not None else (1, 35)
        chapter_files = [] if args.all_theorems else validate_chapter_files(ROOT, low, high)
        run_audits(ROOT, chapter_files, all_theorems=args.chapters is None)
    except TrustGateError as error:
        print(f"v1 trust gate failed: {error}", file=sys.stderr)
        return 1
    if chapter_files:
        print(f"Chapter trust tests passed for Chapters {low:02d}-{high:02d}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
