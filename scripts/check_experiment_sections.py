#!/usr/bin/env python3
"""Check the book's section-level execution audit against the live evidence."""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))
from scripts.check_book_coverage import MAP_HEADER
from scripts.csv_contract import INVENTORY_HEADER, load_strict_dict_rows
from scripts.proof_contracts import load_contracts

AUDIT = Path("docs/experiments/sections.csv")
FIELDS = ["section", "title", "mode", "contract", "inputs", "cost", "limits", "entry"]
MODES = ("executable", "model", "theorem")
NAME = re.compile(r"CLRS(?:\.[A-Za-z_][A-Za-z0-9_'?!]*)+")


def evidence(root=ROOT):
    edition = load_strict_dict_rows(root / "docs/clrs-fourth-edition-map.csv", MAP_HEADER)
    sections = [r for r in edition if 1 <= int(r["chapter_no"]) <= 35]
    inventory = load_strict_dict_rows(root / "docs/clrs-theorems.csv", INVENTORY_HEADER)
    _, contracts = load_contracts(root)
    return (sections, {r["section_no"] for r in inventory},
            {r["id"]: r for r in contracts.values()})


def validate(rows, edition, theorem_sections, contracts):
    """One representative per mapped section. Several sections may study the same entry."""
    expected = [r["section_no"] for r in edition]
    if len(set(expected)) != len(expected) or [r["section"] for r in rows] != expected:
        raise ValueError("Expected each main-text section exactly once in edition order")
    covered = {r["section_no"] for r in edition if r["chapter_no"] != "1"}
    if covered != theorem_sections or covered != {c["section"] for c in contracts.values()}:
        raise ValueError("Section coverage differs across edition, theorem inventory and contracts")
    for r, meta in zip(rows, edition):
        key = r["section"]
        if not re.fullmatch(r"[1-9][0-9]*\.[1-9][0-9]*", key) or key.split(".")[0] != meta["chapter_no"]:
            raise ValueError(f"{key}: invalid section number")
        if r["title"] != meta["section_title"] or not r["limits"].strip():
            raise ValueError(f"{key}: stale title or missing limits")
        if key not in covered:
            if r["mode"] != "prose" or any(r[k] for k in ("contract", "inputs", "cost", "entry")):
                raise ValueError(f"{key}: Chapter 1 is prose only")
            continue
        contract = contracts.get(r["contract"])
        if not contract or contract["section"] != key:
            raise ValueError(f"{key}: missing or misplaced contract")
        if r["inputs"] != contract["assumptions"] or r["cost"] != contract["cost"]:
            raise ValueError(f"{key}: review changed inputs or cost against {r['contract']}")
        if r["mode"] not in MODES or (r["mode"] == "theorem") != (r["entry"] == ""):
            raise ValueError(f"{key}: inconsistent mode and entry")
        if (not NAME.fullmatch(contract["declaration"])
                or (r["entry"] and r["entry"] != "Batteries.UnionFind.find"
                    and not NAME.fullmatch(r["entry"]))):
            raise ValueError(f"{key}: invalid Lean name")


# Check the actual theorem type, including any hypotheses. A mention alone does
# not establish that the result or cost is about the return value of this entry.
PROBE = """
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let rows : List (String × Name × Name) := [%s]
  for (key, decl, entry) in rows do
    let some (.thmInfo thm) := env.find? decl | throwError "{key}: missing theorem {decl}"
    if entry == Name.anonymous then continue
    unless thm.type.getUsedConstants.contains entry do
      throwError "{key}: {entry} absent from the type of {decl}"
    let some (.defnInfo fn) := env.find? entry | throwError "{key}: expected a definition {entry}"
    liftTermElabM do
      forallTelescope fn.type fun _ result => do
        if result.isSort || (← isProp result) then
          throwError "{key}: {entry} must return data"
"""


def lean_source(rows, contracts):
    """Compile ordinary aliases so a noncomputable definition cannot be promoted by metadata."""
    lines = ["import CLRSLean.FourthEdition"]
    checks = []
    for r in rows:
        if r["mode"] == "prose":
            continue
        key = r["section"]
        proof = contracts[r["contract"]]["declaration"]
        entry = r["entry"]
        name = f"`{entry}" if entry else "Name.anonymous"
        checks.append(f'("{key}", `{proof}, {name})')
        if r["mode"] == "executable":
            lines.append(f"def auditSection_{key.replace('.', '_')} := @{entry}")
    lines.append(PROBE % ",\n    ".join(checks))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check types and compile execution entries")
    args = parser.parse_args()
    rows = load_strict_dict_rows(ROOT / AUDIT, FIELDS)
    edition, theorem_sections, contracts = evidence()
    validate(rows, edition, theorem_sections, contracts)
    if args.lean:
        subprocess.run(["lake", "env", "lean", "-j2", "--stdin"], cwd=ROOT, text=True,
                       input=lean_source(rows, contracts), check=True)
    counts = Counter(r["mode"] for r in rows)
    summary = ", ".join(f"{counts[mode]} {mode}" for mode in (*MODES, "prose"))
    print(f"Section audit passed ({'metadata + Lean' if args.lean else 'metadata'}). {summary}.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
