"""Public Lean declarations, typed contracts and linked regression cases."""

from __future__ import annotations

from collections import Counter
import csv
from pathlib import Path
import re

from scripts.check_literate_config import canonical_sections
from scripts.csv_contract import INVENTORY_HEADER, load_strict_dict_rows
from scripts.lean_source import strip_lean_comments_and_strings

ROOT = Path(__file__).resolve().parents[1]
TRUST = re.compile(r"^#assert_axioms[ \t]+(CLRS\.\S+)", re.M)
# Trust files use top-level examples with indented continuations. Require a
# result type outside the binders, even for examples with a local let or have.
EXAMPLE = re.compile(r"^example\b.*?(?=^\S|\Z)", re.M | re.S)
RESULT_TYPE = re.compile(r"(?:^example|[\])}])\s*:(?!=)")
APPLICATION = re.compile(r":=\s*(CLRS\.[\w.'?!]+)(?=\s|$)")
SECTION = re.compile(r"\.Chapter_(\d+)\.Section_\d+_(\d+)_")
REGRESSION = re.compile(r"Chapter_([0-9]{2})_[A-Za-z0-9_]+\.lean")
CONTRACT_FIELDS = {
    "id", "section", "declaration", "claim", "assumptions", "model", "cost", "regression"
}


def section_id(module: str) -> str:
    match = SECTION.search(module)
    if not match:
        raise ValueError(f"Not a reader section: {module}")
    return ".".join(str(int(part)) for part in match.groups())


def contract_rows(root: Path = ROOT, *, regressions_only: bool = False) -> list[dict[str, str]]:
    """Read the contract CSV once and validate all linked file names.

    The regression runner also accepts a projection containing just the
    regression column. When section is present, check chapter ownership
    before deduplicating paths shared by several declarations.
    """
    with (root / "docs/literate/proof-contracts.csv").open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream)
        header = reader.fieldnames or []
        if ("regression" not in header or len(header) != len(set(header))
                or (not regressions_only and set(header) != CONTRACT_FIELDS)):
            raise ValueError("Malformed proof contract header")
        rows = []
        for row in reader:
            if None in row or None in row.values():
                raise ValueError(f"Malformed proof contract row on line {reader.line_num}")
            case = row["regression"]
            if not case and not regressions_only:
                raise ValueError(f"Missing regression on line {reader.line_num}")
            if case:
                match = REGRESSION.fullmatch(case)
                if not match:
                    raise ValueError(f"Unknown regression: {case}")
                if "section" in row and str(int(match[1])) != row["section"].partition(".")[0]:
                    raise ValueError(f"Unknown regression: {case} for section {row['section']}")
            rows.append(row)
    if not rows:
        raise ValueError("Missing contracts")
    return rows


def regression_cases(root: Path = ROOT) -> set[str]:
    """Select linked tests without reading the trust files or theorem inventory."""
    return {row["regression"] for row in contract_rows(root, regressions_only=True)
            if row["regression"]}


def name_suffixes(name: str):
    """Enumerate valid qualified suffixes, from the short name to the full name."""
    parts = name.split(".")
    for i in reversed(range(len(parts))):
        yield ".".join(parts[i:])


def load_contracts(root=ROOT):
    """Validate stable IDs, chapter ownership and links to elaborated examples."""
    rows = contract_rows(root)
    declarations = {r["declaration"] for r in rows}
    suffixes = Counter(s for name in declarations for s in name_suffixes(name))
    sections = {section_id(module) for module in canonical_sections()}
    ids, contracts, targets = set(), {}, {}
    cases = {}
    for chapter in range(1, 36):
        test = f"tests/Trust/Chapter_{chapter:02d}.lean"
        text = strip_lean_comments_and_strings((root / test).read_text(encoding="utf-8"))
        names = TRUST.findall(text)
        typed = {name for example in EXAMPLE.findall(text)
                 if RESULT_TYPE.search(example.partition(":=")[0])
                 for name in APPLICATION.findall(example)}
        if chapter > 1 and not names:
            raise ValueError(f"No public trust declarations in {test}")
        for name in names:
            if name in targets:
                raise ValueError(f"Duplicate trust declaration: {name}")
            targets[name] = dict(chapter=chapter, declaration=name, test=test)
        for row in rows:
            if row["section"].partition(".")[0] != str(chapter):
                continue
            name, key = row["declaration"], row["id"]
            if (not re.fullmatch(r"[a-z][a-z0-9-]*", key) or key in ids or name in contracts
                    or row["section"] not in sections or name not in names
                    or any(not v.strip() for k, v in row.items() if k != "regression")):
                raise ValueError(f"Invalid or duplicate proof contract: {key}")
            # Lean checks the proposition. Reject bare #check commands and comments.
            if name not in typed:
                raise ValueError(f"{test}: missing typed contract for {name}")
            regression = row["regression"]
            if regression not in cases:
                path = root / "tests" / regression
                if not path.is_file():
                    raise ValueError(f"Unknown regression: {regression}")
                code = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
                cases[regression] = re.sub(r"(?m)^[ \t]*#.*$", "", code)
            # A unique short name also supports field notation such as G.bfsState_correct.
            # Shared names must include a distinguishing namespace in the application.
            suffix = next((s for s in name_suffixes(name) if suffixes[s] == 1), name)
            if not re.search(rf"(?<![\w'?!]){re.escape(suffix)}(?![\w'?!])", cases[regression]):
                raise ValueError(f"{regression}: missing use of {name}")
            ids.add(key)
            contracts[name] = row
    if len(rows) != len(ids):
        raise ValueError("Missing contracts or unknown chapter")
    return targets, contracts


def inventory_rows(root: Path = ROOT) -> list[dict[str, str]]:
    """Keep the CSV order, which fixes the first occurrence of each theorem type."""
    return load_strict_dict_rows(root / "docs/clrs-theorems.csv", INVENTORY_HEADER)


def add_inventory(targets, root=ROOT, *, rows=None):
    """One primary fourth-edition section per theorem, even for shared sources."""
    if rows is None:
        rows = inventory_rows(root)
    for row in rows:
        name, section = row["declaration"], row["section_no"]
        chapter = int(section.partition(".")[0])
        target = targets.setdefault(name, dict(
            chapter=chapter, declaration=name, test="tests/Trust/TheoremInventory.lean"))
        if "inventory" in target or target["chapter"] != chapter:
            raise ValueError(f"Duplicate or misplaced inventory declaration: {name}")
        target["inventory"] = dict(section=section, module=row["module"],
                                   line=int(row["line"]), type_hash=row["type_hash"])
