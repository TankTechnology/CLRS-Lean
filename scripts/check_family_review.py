#!/usr/bin/env python3
"""Check individual family decisions and optionally their elaborated Lean evidence."""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))

from scripts import check_theorem_roles as ledger
from scripts.check_contract_uses import check_file
from scripts.csv_contract import load_strict_dict_rows
from scripts.lean_source import strip_lean_comments_and_strings

REVIEW = ROOT / "docs/audits/family-review/decisions.csv"
REGRESSION = ROOT / "tests/FamilyReviewBoundaries.lean"
PRIORITY = ROOT / "tests/FamilyReviewPriority.lean"
FIELDS = "section family declaration decision boundary prior_mention example_line review_hash".split()
DECISIONS = {"support", "model", "candidate", "priority", "tested"}


def selected_family():
    roles = ledger.unique(load_strict_dict_rows(ledger.ROLES, ledger.FIELDS), "declaration")
    ledger.validate(roles, *ledger.inputs())
    return {n: r for n, r in roles.items() if r["inventory"] == "selected" and r["role"] == "family"}


def mentions(files, names, root=ROOT):
    """Record an exact-name mention, preferring a non-command line. This is lexical only."""
    result = {}
    for path in sorted(files):
        source = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        for number, line in enumerate(source.splitlines(), 1):
            kind = "command" if line.lstrip().startswith("#") else "code"
            for name in re.findall(r"[\w'?.!]+", line):
                if name in names:
                    ref = f"{kind}@{path.relative_to(root)}:{number}"
                    if name not in result or (kind == "code" and result[name].startswith("command@")):
                        result[name] = ref
    return result


def prior_mentions(names):
    files = (p for p in (ROOT / "tests").rglob("*.lean") if not p.name.startswith("FamilyReview"))
    return mentions(files, names)


def examples(source, names):
    """Map direct qualified applications to their enclosing anonymous examples."""
    result, current = {}, None
    code = strip_lean_comments_and_strings(source)
    for number, line in enumerate(code.splitlines(), 1):
        if re.match(r"^example\b", line):
            current = number
        elif line and not line.startswith((" ", "\t")):
            current = None
        if current:
            for name in re.findall(r"[\w'?.!]+", line):
                # Projection notation follows the theorem name in one of the iff proofs.
                name = name.removesuffix(".mpr").removesuffix(".mp")
                if name in names:
                    if name in result and result[name] != current:
                        raise ValueError(f"Ambiguous example for {name}")
                    result[name] = current
    return result


def review_key(row, role, source):
    return ledger.digest(role["review_hash"], [row[k] for k in FIELDS[:-1]],
                         ledger.digest(source) if row["example_line"] != "-" else None)


def validate(rows, roles, prior, source):
    decisions = ledger.unique(rows, "declaration")
    ledger.same_names(decisions, roles, "Individual reviews")
    evidence = examples(source, roles)
    if not evidence:
        raise ValueError("Missing boundary examples")
    seen = set()
    for name, row in decisions.items():
        role = roles[name]
        if (row["family"], row["section"]) != (role["evidence"], role["section"]):
            raise ValueError(f"Moved family or section for {name}")
        if row["decision"] not in DECISIONS:
            raise ValueError(f"Unknown decision for {name}")
        note = row["boundary"].strip().casefold()
        if len(note.split()) < 5 or note in seen:
            raise ValueError(f"Missing or repeated boundary for {name}")
        seen.add(note)
        if row["prior_mention"] != prior.get(name, "-"):
            raise ValueError(f"Review changed test mention for {name}")
        if (row["decision"] == "tested") != (name in evidence) or \
                row["example_line"] != str(evidence.get(name, "-")):
            raise ValueError(f"Changed boundary example for {name}")
        if row["review_hash"] != review_key(row, role, source):
            raise ValueError(f"Reopen individual review for {name}")
    return evidence


def priority_examples(rows, source):
    """Keep follow-up evidence independent of the original decision snapshot."""
    names = {row["declaration"] for row in rows if row["decision"] == "priority"}
    code = strip_lean_comments_and_strings(source)
    if re.search(r"\b(?:native_decide|sorry|admit|axiom)\b", code):
        raise ValueError("Priority examples require kernel-checked proofs")
    assertions = re.findall(r"(?m)^#assert_axioms[ \t]+([\w'?.!]+)[ \t]*$", code)
    ledger.same_names(assertions, names, "Priority axiom checks")
    evidence = examples(source, names)
    ledger.same_names(evidence, names, "Priority examples")
    return evidence


def verify_paths(evidence, path=REGRESSION):
    paths = check_file(path, set(evidence), set(evidence.values()))
    for name, expected in evidence.items():
        if paths[name][0] != expected:
            raise ValueError(f"Review compiled proof path for {name}")


def compiled_statements(roles):
    """Read the statements actually imported by Lean, checking owner and signature."""
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "FamilyStatements.lean"
        output = path.with_suffix(".tsv")
        path.write_text('''import CLRSLean.FourthEdition
import Lean

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/audits/theorem-roles.csv"
  let mut buf := ""
  for row in rows[1:] do
    let [_, _, inventory, decl, owner, signature, role, _, _] := row.splitOn ","
      | throwError "Malformed review decision: {row}"
    if role != "family" || inventory != "selected" then continue
    let name := decl.toName
    let some info := env.find? name | throwError "Missing declaration: {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner: {name}"
    let actual := env.header.moduleNames[idx.toNat]!
    if actual != owner.toName || signature.toNat? != some info.type.hash.toNat then
      throwError "Reopen {name}: found {actual}, signature {info.type.hash}"
    let ty ← Elab.Command.liftTermElabM do
      let e ← Meta.ppExpr info.type
      return e.pretty 320
    buf := buf ++ decl ++ "\\t" ++ (ty.replace "\\n" " ") ++ "\\n"
  IO.FS.writeFile ''' + json.dumps(str(output)) + ' buf\n', encoding="utf-8")
        subprocess.run(["lean", "-R", tmp, str(path)], check=True, cwd=ROOT)
        result = dict(line.split("\t", 1) for line in output.read_text(encoding="utf-8").splitlines())
    ledger.same_names(result, roles, "Compiled statements")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="check compiled owners, types and proof paths")
    parser.add_argument("--statements", type=Path, help="also write compiled propositions to a new CSV")
    parser.add_argument("--show-key", metavar="NAME", help="print one manually reviewed row's digest")
    args = parser.parse_args()
    roles = selected_family()
    rows = load_strict_dict_rows(REVIEW, FIELDS)
    source = REGRESSION.read_text(encoding="utf-8")
    if args.show_key:
        if args.show_key not in roles:
            raise ValueError(f"Unknown selected family declaration {args.show_key}")
        row = ledger.unique(rows, "declaration")[args.show_key]
        print(review_key(row, roles[args.show_key], source))
        return
    prior = prior_mentions(roles)
    evidence = validate(rows, roles, prior, source)
    priority = priority_examples(rows, PRIORITY.read_text(encoding="utf-8"))
    counts = Counter(r["decision"] for r in rows)
    print(f"Checked {len(rows)} family decisions. " +
          ", ".join(f"{k} {counts[k]}" for k in sorted(counts)))
    if args.lean or args.statements:
        statements = compiled_statements(roles)
        verify_paths(evidence)
        verify_paths(priority, PRIORITY)
        if args.statements:
            with args.statements.open("x", encoding="utf-8", newline="") as out:
                writer = csv.DictWriter(out, [*FIELDS, "statement"], lineterminator="\n")
                writer.writeheader()
                for row in rows:
                    writer.writerow(dict(row, statement=statements[row["declaration"]]))
        print(f"Verified {len(statements)} compiled types and {len(evidence)} proof paths "
              f"in {len(set(evidence.values()))} examples, plus {len(priority)} priority proof paths.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
