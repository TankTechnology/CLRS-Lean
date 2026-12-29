#!/usr/bin/env python3
"""Verify that linked regression examples use each contract in a Lean proof body."""

import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
if not __package__:
    sys.path.insert(0, str(ROOT))
from scripts.lean_source import strip_lean_comments_and_strings
from scripts.proof_contracts import load_contracts

FIELDS = ["id", "section", "regression", "declaration", "example_line", "body_path"]
MARKER = "contractProofAt"

# Lean discards anonymous examples. Keep the original terms as private theorems
# and extract only value dependencies, never types or imported proof bodies.
PROBE = """
open Lean in
run_cmd do
  let locals := (← getEnv).constants.map₂
  let targets : List String := %s
  let mut bodies : Array (Array String) := #[]
  for (name, info) in locals do
    let some body := info.value? true | continue
    let mut row := #[name.toString, if info.isTheorem then "thm" else "def"]
    -- Binder domains and let annotations appear even in the compiled value.
    -- Inspect the computation/proof and omit these repeated type expressions.
    let mut todo := [body]
    let mut seen : Std.HashSet Expr := {}
    let mut deps : NameSet := {}
    repeat
      let e :: rest := todo | break
      todo := rest
      if seen.contains e then continue
      seen := seen.insert e
      match e with
      | .lam _ _ b _ | .mdata _ b | .proj _ _ b => todo := b :: todo
      | .letE _ _ v b _ => todo := v :: b :: todo
      | .app f a => todo := f :: a :: todo
      | .const n _ => deps := deps.insert n
      | _ => pure ()
    for dep in deps do
      let localBody := (locals.find? dep).bind fun c => c.value? true
      if localBody.isSome || targets.contains dep.toString then
        row := row.push dep.toString
    bodies := bodies.push row
  IO.FS.writeFile %s (toJson bodies).compress
"""


def instrument(source, only_lines=None):
    code = strip_lean_comments_and_strings(source)
    if MARKER in code:
        raise ValueError(f"reserved proof name prefix {MARKER}")
    lines = source.split("\n")
    examples = set()
    for i, line in enumerate(code.split("\n")):
        match = re.match(r"[ \t]*(example)(?=\s|$)", line)
        if match and (only_lines is None or i + 1 in only_lines):
            examples.add(i + 1)
            a, b = match.span(1)
            lines[i] = lines[i][:a] + f"private theorem {MARKER}{i + 1}" + lines[i][b:]
    if only_lines is not None and only_lines != examples:
        raise ValueError("missing recorded example line")
    if not examples:
        raise ValueError("no regression examples")
    return "\n".join(lines), examples


def proof_paths(rows, examples, targets):
    """Find a shortest local proof path from an example to each exact target."""
    graph, roots = {}, {}
    if not isinstance(rows, list) or not targets:
        raise ValueError("invalid Lean body data")
    for row in rows:
        if (not isinstance(row, list) or len(row) < 2
                or not all(isinstance(x, str) and x for x in row)
                or row[1] not in {"thm", "def"} or row[0] in graph or row[0] in targets):
            raise ValueError("invalid Lean body record")
        name, kind, *deps = row
        graph[name] = deps
        match = re.search(rf"(?:^|\.){MARKER}(\d+)$", name)
        if match:
            line = int(match[1])
            if kind != "thm" or line in roots:
                raise ValueError("invalid example body")
            roots[line] = name
    if roots.keys() != examples or not roots:
        raise ValueError("missing or unexpected example bodies")
    if any(dep not in graph and dep not in targets for deps in graph.values() for dep in deps):
        raise ValueError("unknown proof dependency")

    queue = deque((line, [name]) for line, name in sorted(roots.items()))
    visited, found = set(), {}
    while queue:
        line, path = queue.popleft()
        name = path[-1]
        if name in visited:
            continue
        visited.add(name)
        if name in targets:
            found[name] = (line, " -> ".join(path))
        elif name in graph:
            queue.extend((line, path + [dep]) for dep in graph[name])
    missing = targets - found.keys()
    if missing:
        raise ValueError("no proof path to " + ", ".join(sorted(missing)))
    return found


def check_file(path, targets, only_lines=None):
    try:
        source, examples = instrument(path.read_text(encoding="utf-8"), only_lines)
        with TemporaryDirectory() as directory:
            copy = Path(directory) / path.name
            output = copy.with_suffix(".json")
            probe = PROBE % (json.dumps(sorted(targets), ensure_ascii=False),
                             json.dumps(str(output), ensure_ascii=False))
            copy.write_text(source + "\n" + probe, encoding="utf-8")
            process = subprocess.run(
                ["lean", "-R", directory, str(copy)], cwd=ROOT,
                env={**os.environ, "LEAN_NUM_THREADS": "2"},
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if process.returncode:
                raise ValueError(f"Lean exited with {process.returncode}\n{process.stdout}")
            data = json.loads(output.read_text(encoding="utf-8"))
            return proof_paths(data, examples, targets)
    except (OSError, ValueError) as exc:
        raise ValueError(f"{path.name}: {exc}") from exc


def select_contracts(contracts, files):
    if not files:
        return contracts
    requested = {s.removeprefix("tests/") for s in files}
    unknown = requested - {r["regression"] for r in contracts.values()}
    if unknown:
        raise ValueError("Unregistered regression: " + ", ".join(sorted(unknown)))
    return {n: r for n, r in contracts.items() if r["regression"] in requested}


def check_probe():
    """Verify both directions against real elaborated bodies, including a binder-only use."""
    with TemporaryDirectory() as directory:
        path = Path(directory) / "ContractFixture.lean"
        path.write_text("import Lean\n"
                        "example : 1 + 1 = 2 := Nat.add_comm 1 1\n"
                        "example (_ : Nat.mul_comm 1 1 = Nat.mul_comm 1 1) : True := trivial\n",
                        encoding="utf-8")
        check_file(path, {"Nat.add_comm"})
        try:
            check_file(path, {"Nat.mul_comm"})
        except ValueError as exc:
            if "no proof path to Nat.mul_comm" in str(exc):
                return
            raise
        raise ValueError("A binder annotation passed the proof-body check")


def check_reviewed_examples(jobs, report):
    """Retain only named evidence lines. Other examples can return data instead of proofs."""
    cases = defaultdict(dict)
    with (ROOT / "docs/audits/theorem-roles.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            if row["role"] == "example":
                path, line = row["evidence"].split(":")
                cases[path][row["declaration"]] = int(line)
    if not cases:
        raise ValueError("No recorded examples")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = {path: pool.submit(check_file, ROOT / path, set(lines), set(lines.values()))
                 for path, lines in cases.items()}
        results = []
        for path, task in tasks.items():
            for name, (line, proof) in task.result().items():
                if cases[path][name] != line:
                    raise ValueError(f"{name}: review the proof at {path}:{line}")
                results.append([name, path, line, proof])
    if report:
        with report.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(["declaration", "file", "line", "path"])
            writer.writerows(sorted(results))
    print(f"Verified {len(results)} reviewed examples in {len(cases)} files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    parser.add_argument("--report", type=Path, help="Write a CSV of verified proof paths")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reviewed-examples", action="store_true", help="verify the example roles")
    mode.add_argument("--file", action="append", help="restrict to a linked file (repeatable)")
    mode.add_argument("--self-test", action="store_true", help="run the compiled probe fixture only")
    args = parser.parse_args()
    if args.reviewed_examples:
        return check_reviewed_examples(args.jobs, args.report)
    if args.self_test:
        check_probe()
        print("Compiled proof-body fixture passed.")
        return
    _, contracts = load_contracts()
    contracts = select_contracts(contracts, args.file)
    cases = defaultdict(set)
    for name, row in contracts.items():
        cases[row["regression"]].add(name)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        jobs = [pool.submit(check_file, ROOT / "tests" / case, names)
                for case, names in cases.items()]
        paths = {name: path for job in jobs for name, path in job.result().items()}
    if args.report:
        with args.report.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, FIELDS, extrasaction="ignore", lineterminator="\n")
            writer.writeheader()
            for name, row in contracts.items():
                line, path = paths[name]
                writer.writerow(dict(row, example_line=line, body_path=path))
    print(f"Verified {len(paths)} contract uses in {len(cases)} regression files.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
