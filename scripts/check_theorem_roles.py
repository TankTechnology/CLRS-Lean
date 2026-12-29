#!/usr/bin/env python3
"""Check decisions, section ownership and review inputs for the public Lean surface."""

from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))
from scripts.check_semantics import read_reviews
from scripts.csv_contract import load_strict_dict_rows
from scripts.lean_source import strip_lean_comments_and_strings
from scripts.proof_contracts import load_contracts, add_inventory

AUDIT = ROOT / "docs/audits"
PLAN = ROOT / "docs/plans/theorem-contract-depth"
ROLES = AUDIT / "theorem-roles.csv"
SCOPES = AUDIT / "review-families.csv"
FIELDS = "chapter section inventory declaration module type_hash role evidence review_hash".split()
FAMILY_FIELDS = ["section", "scope"]
PLAN_FIELDS = ("chapter section inventory declaration disposition item live_contract chapter_axiom "
               "example contract_ancestor candidate_ancestor signal").split()
CANDIDATE_FIELDS = ("phase item section inventory declaration reason regression_case chapter_axiom "
                    "client example_hint trust_file source line").split()


def unique(rows, field):
    result = {}
    for row in rows:
        key = row[field]
        if not key or key in result or not all(value.strip() for value in row.values()):
            raise ValueError(f"Missing field or duplicate {field}: {key}")
        result[key] = row
    return result


def same_names(actual, expected, label):
    actual, expected = set(actual), set(expected)
    if actual != expected:
        raise ValueError(f"{label} missing {sorted(expected - actual)[:5]}, "
                         f"unexpected {sorted(actual - expected)[:5]}")


def baseline(contracts, targets):
    """Retain every original contract ID and every approved candidate by exact name."""
    triage = load_strict_dict_rows(PLAN / "triage.csv", PLAN_FIELDS)
    candidates = unique([{k: r[k] for k in ("item", "section", "declaration", "inventory")}
                         for r in load_strict_dict_rows(PLAN / "candidates.csv", CANDIDATE_FIELDS)], "item")
    if len(triage) != 1855 or len(candidates) != 140:
        raise ValueError("Incomplete planning snapshot")
    seen, original, accepted = set(), set(), set()
    for row in triage:
        name = row["declaration"]
        if name in seen or name not in targets:
            raise ValueError(f"Missing or duplicate planning declaration: {name}")
        seen.add(name)
        actual = targets[name].get("inventory")
        if (str(targets[name]["chapter"]) != row["chapter"]
                or row["inventory"] != ("selected" if actual else "supplemental")
                or actual and actual["section"] != row["section"]):
            raise ValueError(f"Moved planning declaration: {name}")
        if row["disposition"] not in ("existing", "candidate"):
            continue
        record = contracts.get(name)
        if not record or row["section"] != record["section"]:
            raise ValueError(f"Missing or moved contract: {name}")
        if row["disposition"] == "existing":
            if row["live_contract"] != record["id"]:
                raise ValueError(f"Original ID changed: {name}")
            original.add(record["id"])
        else:
            item = row["item"]
            if item not in candidates or any(row[k] != candidates[item][k]
                                            for k in ("declaration", "section", "inventory")):
                raise ValueError(f"Mismatched candidate: {name}")
            accepted.add(item)
    if len(original) != 174 or accepted != candidates.keys():
        raise ValueError("Missing original contract or candidate")


@lru_cache(maxsize=None)
def test_input(path):
    text = (ROOT / path).read_text(encoding="utf-8")
    return (hashlib.sha256(text.encode()).hexdigest(),
            strip_lean_comments_and_strings(text).splitlines())


def digest(*data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def review_key(row, roles, scopes, targets, contracts, anchors, notes):
    """Pin review inputs, never the unstable path through generated Lean helper names."""
    name, role, evidence = (row[k] for k in ("declaration", "role", "evidence"))
    target = targets[name]
    chapter, section = row["chapter"], row["section"]
    selection = target.get("inventory")
    if str(target["chapter"]) != chapter or section.split(".")[0] != chapter or section not in scopes:
        raise ValueError(f"Wrong chapter or section: {name}")
    if (row["inventory"] != ("selected" if selection else "supplemental")
            or not row["type_hash"].isascii() or not row["type_hash"].isdigit()
            or not row["module"].startswith("CLRSLean.")):
        raise ValueError(f"Wrong population or signature: {name}")
    if selection and any(selection[k] != row[k] for k in ("section", "module", "type_hash")):
        raise ValueError(f"Changed selected statement or owner: {name}")
    if (role == "contract") != (name in contracts):
        raise ValueError(f"Contract role mismatch: {name}")
    if role in {"contract", "dependency"}:
        parent = anchors.get(evidence)
        if not parent or parent not in roles or roles[parent]["role"] != "contract":
            raise ValueError(f"Orphaned parent: {evidence}")
        if (role == "contract") != (parent == name):
            raise ValueError(f"Invalid contract reference: {name}")
        claim = contracts[parent]
        if role == "contract" and section != claim["section"]:
            raise ValueError(f"Misplaced contract: {name}")
        proof = [claim, roles[parent]["type_hash"], scopes[claim["section"]],
                 test_input("tests/" + claim["regression"])[0]]
    elif role == "example":
        match = re.fullmatch(r"(tests/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean):([1-9][0-9]*)", evidence)
        if not match:
            raise ValueError(f"Invalid example: {name}")
        checksum, lines = test_input(match[1])
        line = int(match[2])
        if line > len(lines) or not re.match(r"^\s*example\b", lines[line-1]):
            raise ValueError(f"Missing example: {evidence}")
        proof = checksum
    elif role == "signal":
        if name not in notes or notes[name][0] != evidence:
            raise ValueError(f"Unreviewed signal: {name}")
        proof = notes[name]
    elif role == "family":
        if evidence.partition("/")[0] != section or evidence not in scopes:
            raise ValueError(f"Missing family: {name}")
        proof = scopes[evidence]
    elif role == "trust":
        if target["test"] != evidence or evidence != f"tests/Trust/Chapter_{int(chapter):02d}.lean":
            raise ValueError(f"Invalid chapter check: {name}")
        proof = test_input(evidence)[0]
    else:
        raise ValueError(f"Unknown role for {name}: {role}")
    return digest([row[k] for k in FIELDS[:-1]], scopes[section], proof, notes.get(name))


def validate(roles, scopes, targets, contracts, notes):
    same_names(roles, targets, "Declarations")
    sections = {c["section"] for c in contracts.values()}
    families = {r["evidence"] for r in roles.values() if r["role"] == "family"}
    same_names(scopes, sections | families, "Review families")
    anchors = {r["id"]: n for n, r in contracts.items()}
    stale = []
    for name, row in roles.items():
        expected = review_key(row, roles, scopes, targets, contracts, anchors, notes)
        if expected != row["review_hash"]:
            stale.append(name)
    if stale:
        raise ValueError(f"Reopen {len(stale)} changed reviews: {', '.join(stale[:6])}")


def inputs():
    targets, contracts = load_contracts()
    add_inventory(targets)
    baseline(contracts, targets)
    families = unique(load_strict_dict_rows(SCOPES, FAMILY_FIELDS), "section")
    scopes = {s: row["scope"] for s, row in families.items()}
    notes = {k[0]: (value[0], k[1:], value[1]) for k, value in
             read_reviews(AUDIT / "semantic-signals.csv", targets).items()}
    return scopes, targets, contracts, notes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show-key", metavar="NAME",
                        help="display the current digest for one manually reviewed declaration")
    args = parser.parse_args()
    roles = unique(load_strict_dict_rows(ROLES, FIELDS), "declaration")
    scopes, targets, contracts, notes = inputs()
    if args.show_key:
        if args.show_key not in roles or args.show_key not in targets:
            raise ValueError(f"Unknown declaration: {args.show_key}")
        anchors = {r["id"]: n for n, r in contracts.items()}
        print(review_key(roles[args.show_key], roles, scopes, targets, contracts, anchors, notes))
        return
    validate(roles, scopes, targets, contracts, notes)
    counts = Counter(row["role"] for row in roles.values())
    sections = {r["section"] for r in roles.values()}
    print(f"Checked {len(roles)} decisions in {len(sections)} sections. "
          + ", ".join(f"{k} {counts[k]}" for k in sorted(counts)))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
