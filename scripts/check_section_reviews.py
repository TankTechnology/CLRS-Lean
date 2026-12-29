#!/usr/bin/env python3
"""Reconcile the closed fourth-edition worklist with the live proof and test ledgers."""

from collections import Counter
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))
from scripts.check_book_coverage import load_map, split_source_modules
from scripts.csv_contract import load_strict_dict_rows
from scripts.lean_source import module_source, strip_lean_comments_and_strings
from scripts.proof_contracts import add_inventory, load_contracts

WORKLIST = Path("docs/plans/whole-book-lean-quality/sections.csv")
FIELDS = ["phase", "section", "title", "baseline_selected", "baseline_contracts",
          "baseline_unlinked", "proof_track", "review_question", "status", "evidence",
          "declaration"]
TEST = re.compile(r"\btests/(?:\w+/)*\w+\.lean\b")
TEST_BODY = re.compile(r"\b(?:example|theorem|lemma)\b|#guard\b")
# Some tracks have multiple independent conclusions or supporting sections.
TRACKS = {
    "20.4": ("DAG", {"dag-cycles"}),
    "20.5": ("DAG", {"finish-stack"}),
    "22.2": ("DAG", {"dag-distances", "dag-work"}),
    "24.2": ("Flow", {"flow-cut", "flow-searches", "flow-stop"}),
    "10.1": ("FIFO", {"circular-fifo"}),
    "18.3": ("B-tree", {"btree-fused"}),
    "7.3": ("Choices", {"quicksort-traces"}),
    "9.2": ("Choices", {"select-traces"}),
    "14.4": ("LCS", {"lcs-traceback"}),
}


def validate(rows, edition, targets, contracts, root=ROOT):
    """Check evidence links. The trust gate elaborates the referenced declarations."""
    sections = {r["section_no"]: r for r in edition}
    ids = Counter(row["section"] for row in rows)
    missing = sections.keys() - ids.keys()
    if missing:
        raise ValueError(f"Missing section reviews: {sorted(missing)}")
    if len(sections) != len(edition) or any(n != 1 for n in ids.values()):
        raise ValueError("Duplicate section ID")
    if ids.keys() - sections.keys():
        raise ValueError("Unknown section ID")
    contract_sections = {v["id"]: v["section"] for v in contracts.values()}
    chapters = {int(sec.partition(".")[0]) for sec in contract_sections.values()}
    if chapters != set(range(2, 36)):
        raise ValueError("Missing chapter contracts")
    if len(contract_sections) < 48:
        raise ValueError("Fewer than 48 distinct contracts")
    baseline = set()
    checked_tests = set()
    for row in rows:
        key = row["section"]
        meta = sections[key]
        chapter = int(meta["chapter_no"])
        if (meta["section_title"] != row["title"] or not row["review_question"].strip()
                or row["phase"] not in {"1", "2", "3", "4", "5", "6"}):
            raise ValueError(f"{key}: stale or incomplete section metadata")
        track, required = TRACKS.get(key, ("", set()))
        if row["proof_track"] != track or any(contract_sections.get(k) != key for k in required):
            raise ValueError(f"{key}: missing or misplaced proof track")
        original = set(row["baseline_contracts"].split())
        if (not set(row["baseline_unlinked"].split()) <= original
                or baseline.intersection(original)
                or any(contract_sections.get(k) != key for k in original)):
            raise ValueError(f"{key}: missing or moved baseline contract")
        baseline.update(original)
        evidence = row["evidence"]
        name = row["declaration"]
        if chapter in (0, 1):
            modules = split_source_modules(meta["source_modules"])
            rationale = evidence
            for module in modules:
                rationale = rationale.replace(module, "")
            if (row["status"] != "scoped" or name or row["proof_track"] or not modules
                    or not re.search(r"\w", re.sub(r"\bSee\b", "", rationale))
                    or any(m not in evidence or not module_source(root, m).is_file()
                           for m in modules)):
                raise ValueError(f"{key}: missing scope or source justification")
            continue
        if row["status"] != "verified" or not evidence.startswith((name + " ", name + ". ")):
            raise ValueError(f"{key}: missing verified evidence")
        # Ownership of historical namespaces follows the inventory or chapter trust file.
        info = targets.get(name)
        if not info or info["chapter"] != chapter:
            raise ValueError(f"{key}: unknown or misplaced declaration {name}")
        for owner in (info.get("inventory", {}), contracts.get(name, {})):
            if owner and owner["section"] != key:
                raise ValueError(f"{key}: declaration belongs to {owner['section']}")
        tests = TEST.findall(evidence)
        if not tests:
            raise ValueError(f"{key}: missing Lean test reference")
        for test in tests:
            if test in checked_tests:
                continue
            path = root / test
            if not path.is_file():
                raise ValueError(f"{key}: missing Lean test reference {test}")
            code = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
            if not TEST_BODY.search(code):
                raise ValueError(f"{key}: no regression in {test}")
            checked_tests.add(test)
    if sum(int(row["baseline_selected"]) for row in rows) != 1689:
        raise ValueError("Incomplete selected theorem baseline")
    if len(baseline) != 34:
        raise ValueError("Incomplete baseline contract inventory")


def main():
    rows = load_strict_dict_rows(ROOT / WORKLIST, FIELDS)
    targets, contracts = load_contracts()
    add_inventory(targets)
    validate(rows, load_map(ROOT), targets, contracts)
    counts = Counter(row["status"] for row in rows)
    print(f"Section reviews OK ({counts['verified']} verified, {counts['scoped']} scoped, "
          f"{len(contracts)} linked contracts)")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
