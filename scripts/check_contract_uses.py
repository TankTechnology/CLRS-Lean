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
    for dep in body.getUsedConstants do
      let localBody := (locals.find? dep).bind fun c => c.value? true
      if localBody.isSome || targets.contains dep.toString then
        row := row.push dep.toString
    bodies := bodies.push row
  IO.FS.writeFile %s (toJson bodies).compress
"""


def instrument(source):
    code = strip_lean_comments_and_strings(source)
    if MARKER in code:
        raise ValueError(f"reserved proof name prefix {MARKER}")
    lines = source.split("\n")
    examples = set()
    for i, line in enumerate(code.split("\n")):
        match = re.match(r"[ \t]*(example)(?=\s|$)", line)
        if match:
            examples.add(i + 1)
            a, b = match.span(1)
            lines[i] = lines[i][:a] + f"private theorem {MARKER}{i + 1}" + lines[i][b:]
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


def check_file(path, targets):
    try:
        source, examples = instrument(path.read_text(encoding="utf-8"))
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    parser.add_argument("--report", type=Path, help="Write a CSV of verified proof paths")
    args = parser.parse_args()
    _, contracts = load_contracts()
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
