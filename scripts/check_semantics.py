#!/usr/bin/env python3
"""Check public Lean statements against individually reviewed semantic signals."""

from __future__ import annotations

import argparse
import csv
from collections import Counter, defaultdict
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))
from scripts.proof_contracts import add_inventory, inventory_rows, load_contracts

REVIEWS = ROOT / "docs/audits/semantic-signals.csv"
FIELDS = ["declaration", "signal", "detail", "category", "review"]
CATEGORIES = {"alias", "model", "interface", "definition", "erasure"}


@dataclass(frozen=True)
class Entry:
    declaration: str
    module: str
    head: str
    comparison: str
    hypotheses: int
    first: str
    kind: str


def public_names(targets, rows=None):
    """Compare the inventory first. Supplemental names cannot redirect an alias."""
    if rows is None:
        rows = inventory_rows(ROOT)
    primary = [row["declaration"] for row in rows]
    return primary + sorted(set(targets).difference(primary))


def inspect(names):
    with tempfile.TemporaryDirectory() as folder:
        src, out = Path(folder) / "names", Path(folder) / "report.tsv"
        src.write_text("\n".join(names) + "\n", encoding="utf-8")
        subprocess.run(
            ["lake", "env", "lean", "tests/Trust/SemanticAudit.lean"],
            check=True, cwd=ROOT,
            env=dict(os.environ, CLRS_AUDIT_INPUT=str(src), CLRS_AUDIT_OUTPUT=str(out)),
        )
        with out.open(encoding="utf-8") as stream:
            return parse_scan(names, stream)


def parse_scan(names, stream):
    entries = {}
    for row in csv.reader(stream, delimiter="\t"):
        if len(row) != 7:
            raise ValueError(f"Invalid semantic scan row {row}")
        name, module, head, status, hyps, first, kind = row
        original = entries.get(first)
        if name in entries or (first and (
            original is None or original.kind != "theorem" or original.first
        )):
            raise ValueError(f"Invalid name or alias for {name}")
        if (not name or not module or not hyps.isdecimal()
                or status not in {"other", "defeq", "distinct"}
                or kind not in {"theorem", "definition"}):
            raise ValueError(f"Incomplete scan for {name}")
        entries[name] = Entry(name, module, head, status, int(hyps), first, kind)
    if list(entries) != names or not names:
        raise ValueError("Scan does not cover the complete public selection in order")
    return entries


def signals(entries):
    result = set()
    for entry in entries.values():
        if entry.comparison == "defeq":
            result.add((entry.declaration, "defeq", entry.head))
        if entry.first and entry.kind == "theorem":
            result.add((entry.declaration, "same-type", entry.first))
    return result


def read_reviews(path, targets):
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != FIELDS:
            raise ValueError("Invalid semantic review header")
        reviews = {}
        for row in reader:
            if None in row or not all(value and value.strip() for value in row.values()):
                raise ValueError(f"Incomplete review on line {reader.line_num}")
            name, signal, detail, category, review = (row[k] for k in FIELDS)
            key = name, signal, detail
            if key in reviews or name not in targets or category not in CATEGORIES:
                raise ValueError(f"Invalid or duplicate review for {name}")
            if signal == "same-type":
                if name == detail or detail not in targets or category != "alias":
                    raise ValueError(f"Invalid alias for {name}")
            elif signal != "defeq" or category == "alias":
                raise ValueError(f"Invalid signal or category for {name}")
            reviews[key] = (category, review)
        return reviews


def differences(observed, reviews):
    expected = set(reviews)
    return ([f"Unreviewed {row}" for row in sorted(observed - expected)]
            + [f"Stale review {row}" for row in sorted(expected - observed)])


def write_report(path, targets, contracts, entries, reviews):
    reasons = defaultdict(list)
    for (name, _, _), (_, text) in reviews.items():
        reasons[name].append(text)
    with path.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["chapter", "section", "declaration", "module", "kind", "outer_head",
                         "comparison", "prop_binders", "same_type_as", "contract",
                         "regression", "review"])
        for name, e in entries.items():
            target = targets[name]
            note = contracts.get(name, {})
            section = target.get("inventory", {}).get("section", note.get("section", ""))
            writer.writerow([target["chapter"], section, name, e.module, e.kind, e.head,
                             e.comparison, e.hypotheses, e.first, note.get("id", ""),
                             note.get("regression", ""), " ".join(reasons.get(name, ()))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--metadata-only", action="store_true", help="skip Lean elaboration")
    parser.add_argument("--report", type=Path, help="write a per-declaration CSV, even on drift")
    args = parser.parse_args()
    if args.metadata_only and args.report:
        parser.error("--report requires the Lean scan")
    targets, contracts = load_contracts(ROOT)
    rows = inventory_rows(ROOT)
    add_inventory(targets, rows=rows)
    reviews = read_reviews(REVIEWS, targets)
    sections = {r["section"] for r in contracts.values()}
    print(f"{len(contracts)} typed contracts in {len(sections)} sections, {len(reviews)} reviews")
    if args.metadata_only:
        return 0
    entries = inspect(public_names(targets, rows))
    if args.report:
        write_report(args.report, targets, contracts, entries, reviews)
    observed = signals(entries)
    counts = Counter(signal for _, signal, _ in observed)
    inventory = [e for name, e in entries.items() if "inventory" in targets[name]]
    if any(e.kind != "theorem" for e in inventory):
        raise ValueError("Non-theorem in the selected theorem inventory")
    print(f"{len(inventory)} selected theorems, {len(entries)-len(inventory)} supplemental "
          f"declarations, {sum(e.comparison != 'other' for e in entries.values())} outer "
          f"comparisons, {counts['defeq']} definitionally equal operands, "
          f"{counts['same-type']} repeated theorem types")
    errors = differences(observed, reviews)
    if errors:
        print("\n".join(errors), file=sys.stderr)
    return int(bool(errors))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
