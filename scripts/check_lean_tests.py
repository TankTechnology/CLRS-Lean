#!/usr/bin/env python3
"""Run the four CI regression cases or a wider selection from tests/."""

from __future__ import annotations

import argparse
import csv
import re
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CASES = (
    "Chapter_13_PointerRotations.lean",
    "Chapter_14_LCSTabulation.lean",
    "Chapter_17_IntervalInsertion.lean",
    "Chapter_27_CacheValidity.lean",
)
BOUNDARY_CASES = (
    "Chapter_05_HiringThreshold.lean",
    "Chapter_06_IndexedMin_Interface.lean",
    "Chapter_16_AccountingBoundaries.lean",
    "Chapter_34_GeneralClique_Language.lean",
)


def review_cases() -> list[str]:
    """Exercise each linked contract and the counterexamples outside the index."""
    with (ROOT / "docs/literate/proof-contracts.csv").open(encoding="utf-8") as stream:
        cases = {r["regression"] for r in csv.DictReader(stream) if r["regression"]}
    for name in cases:
        if not re.fullmatch(r"Chapter_\d{2}_[A-Za-z0-9_]+\.lean", name):
            raise ValueError(f"Invalid regression file name: {name}")
    return sorted(cases.union(BOUNDARY_CASES))


def select_tests(args: argparse.Namespace) -> list[Path]:
    """Return repository-relative paths. The trust gate owns tests/Trust/."""
    tests = ROOT / "tests"
    if args.review:
        paths = [tests / name for name in review_cases()]
    elif not (args.all or args.interfaces or args.chapter):
        paths = [tests / name for name in CASES]
    else:
        paths = sorted(
            path for path in tests.rglob("*.lean")
            if path.is_file() and tests / "Trust" not in path.parents
        )
        if args.chapter:
            chapter = re.compile(rf"(?:FourthEdition_|Online_)?Chapter_{args.chapter:02d}[_./]")
            paths = [p for p in paths if chapter.match(p.relative_to(tests).as_posix())]
        if args.interfaces:
            paths = [p for p in paths if p.stem.split("_")[-1] == "Interface"]
    return [p.relative_to(ROOT) for p in paths]


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    suite = parser.add_mutually_exclusive_group()
    suite.add_argument("--all", action="store_true", help="all Lean tests outside tests/Trust/")
    suite.add_argument("--review", action="store_true", help="contracts and semantic regressions")
    suite.add_argument("--interfaces", action="store_true", help="only *_Interface.lean files")
    parser.add_argument("--chapter", type=int, metavar="N", help="select tests for chapter N")
    parser.add_argument("--shard", metavar="I/N", help="run one of N round-robin shards (1-based)")
    parser.add_argument("--list", action="store_true", help="print paths without running Lean")
    parser.add_argument("--prebuilt", action="store_true",
                        help="use lean directly inside lake env after building the project")
    args = parser.parse_args(argv)
    if args.chapter is not None and not 1 <= args.chapter <= 35:
        parser.error("chapter must be in 1..35")
    paths = select_tests(args)
    if not paths:
        parser.error("no Lean tests matched this selection")
    for path in paths:
        if not (ROOT / path).is_file():
            parser.error(f"missing Lean regression case: {path}")
    if args.shard is not None:
        match = re.fullmatch(r"(\d+)/(\d+)", args.shard)
        if not match:
            parser.error("expected --shard I/N")
        index, total = map(int, match.groups())
        if not 1 <= index <= total <= len(paths):
            parser.error(f"require 1 <= I <= N <= {len(paths)} for this selection")
        paths = paths[index - 1 :: total]

    for path in paths:
        if args.list:
            print(path)
            continue
        # Some standalone tests import modules outside the root library build.
        command = ["lean", str(path)] if args.prebuilt else ["lake", "lean", str(path)]
        print(f"==> {' '.join(command)}", flush=True)
        result = subprocess.run(command, cwd=ROOT, check=False)
        if result.returncode:
            print(f"Lean regression failed: {path}", file=sys.stderr)
            return result.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
