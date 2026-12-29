# Lean Fast Verification Workflow

Start with the changed file. Build its immediate dependents and run the relevant
tests before building the whole library. Run these examples from the repository
root with the project's Lean toolchain and dependencies installed.

## 1. Check a file

The sources live in `src/CLRSLean/`. Native fourth-edition sections live under
`src/CLRSLean/FourthEdition/`. A Lake module name starts with `CLRSLean` and
omits `src/` and the `.lean` suffix. These commands elaborate the same file
with `lake lean`, which builds the imports first.

```bash
scripts/check.sh src/CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S4_SCC.lean
scripts/check.sh CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S4_SCC
scripts/check.sh FourthEdition/Chapter_20/Section_20_3_DFS/S4_SCC
```

Pass `--build` to write the module's compiled output for its dependents.

```bash
scripts/check.sh --build src/CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S4_SCC.lean
lake --log-level=error build CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S4_SCC
```

For quick feedback during a long edit, `scripts/check.sh --old MODULE` runs
`lake --old build MODULE`. Lake can reuse stale transitive dependencies in
this mode. Repeat the build without `--old` before relying on the result.
Use `scripts/check.sh --help` for other build options.

## 2. Check dependents and the chapter

In fourth-edition Chapter 20, the DFS proof modules include `S1_WhitePath`,
`S2_Intervals`, `S3_Bridge`, and `S4_SCC`. Both `S5_EdgeClassification`
and the strongly connected components section import `S4_SCC` directly.
After changing `S4_SCC`, check both dependents and then the chapter.

```bash
lake --log-level=error build CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S5_EdgeClassification
lake --log-level=error build CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components
lake --log-level=error build CLRSLean.FourthEdition.Chapter_20
```

Standalone tests live in lowercase `tests/`. Pass their paths directly to
`scripts/check.sh`. Use the test runner to select groups by **filename**.
The legacy graph imports use Chapter 22, so check the relevant legacy files
as well as the fourth-edition ones. See the
[edition map](../clrs-fourth-edition-map.csv) for module mappings.

```bash
scripts/check.sh tests/FourthEdition_Chapter_20_Cost_Interface.lean
scripts/check.sh tests/Chapter_22_Interface.lean
python3 scripts/check_lean_tests.py --chapter 20 --list
python3 scripts/check_lean_tests.py --chapter 20
python3 scripts/check_v1_trust_gate.py --chapters 20-20
```

The test runner uses `lake lean` on each file. With `--chapters`, the trust
gate checks only the selected chapter files and the audit command regressions.
It uses `lake env lean`, so build the selected chapters first. For a range
including 33, also build `CLRSLean.Chapter_33` for the online geometry tests.

## 3. Verify the library and regression suites

The root module imports all chapters. Reserve the full build for milestones
such as a cross-chapter change or a chapter status update.

```bash
python3 scripts/check_repository.py
lake --log-level=error build CLRSLean
python3 scripts/check_v1_trust_gate.py
python3 scripts/check_lean_tests.py
lake env python3 scripts/check_lean_tests.py --review --prebuilt
lake env python3 scripts/check_contract_uses.py --self-test
lake env python3 scripts/check_contract_uses.py --jobs 4
lake env python3 scripts/check_contract_uses.py --reviewed-examples --jobs 4
```

The default trust gate runs the audit command regressions, checks every project
theorem, the named inventory and the compiled signatures in the
[review ledger](../audits/theorem-roles.csv), checks the
[semantic review ledger](../audits/semantic-review.md), then elaborates the chapter files under
`tests/Trust/`, including both Chapter 33 files. To omit the chapter tests, use
`python3 scripts/check_v1_trust_gate.py --all-theorems`.

The runner generates a temporary Lean file importing every `.lean` source
under `src/`, including Research and other modules outside the root import
closure. It uses `lake lean` to build any missing or changed imports. The
audit fails if a source cannot be mapped to a `CLRSLean` module, the loaded
module count differs from the source count, or no theorems are found.
Lean checks every theorem declaration, including private and generated helpers,
and every project axiom declaration. The only allowed transitive axioms are
`propext`, `Classical.choice` and `Quot.sound`. This rejects dependencies on
`sorryAx` and compiler-generated axioms from `native_decide`. The reported
theorem count includes implementation details. The chapter tests separately
pin selected public signatures and examples.

The [named inventory](../clrs-theorems.csv) uses comma-free, unquoted fields.
Run `python3 scripts/check_book_coverage.py` to check chapter counts, imports,
section ownership, uniqueness and source lines. After building the library,
run `lake env lean tests/Trust/TheoremInventory.lean` to check the names,
modules, source positions and type hashes against the compiled fourth edition.
An entry's line is the one-based line of its theorem name. When moving a
proof, update that position. For a type change, inspect the old and new
statements and their assumptions before adopting the reported hash. Lean's
expression hash depends on the pinned toolchain and serves as a change
detector. The kernel checks the proof of the current statement. The hash
cannot certify that a statement captures the textbook claim.

The manual **Lean Action CI** workflow runs the metadata checks, library build,
full trust gate, four smoke cases, the semantic regression suite and all
registered proof paths, including a negative fixture. The four
cases cover pointer rotations, LCS tabulation, interval insertion and cache
validity. Select **Also run every Lean interface test** for `*_Interface.lean`
or **Run every standalone Lean test across four shards** for the full suite
and the separate check of the recorded example lines. Locally, use
`lake env python3 scripts/check_contract_uses.py --file tests/Chapter_09_CountedSelection.lean`
to check a single changed regression.
The `--prebuilt` mode invokes Lean directly in the environment set up by
`lake env`. Use it only after the project audit has built all source modules,
including compatibility imports. Finish that build before running shards.

Use `--interfaces` locally for the same set or `--all` for every Lean file
outside `tests/Trust/`. The runner discovers nested directories, fails on
empty selections, and stops at the first failing file. Add `--list` to inspect
the selection without invoking Lean.

```bash
python3 scripts/check_lean_tests.py --interfaces
python3 scripts/check_lean_tests.py --all --list
```

To split a long run, use `--shard I/N` on the same revision. Each shard takes
every Nth path from the sorted selection, starting at position I. All shards
must pass for a complete result. This example runs four shards in sequence.

```bash
for i in 1 2 3 4; do
  python3 scripts/check_lean_tests.py --interfaces --shard "$i/4" || exit 1
done
```

## Troubleshoot slow builds

Measure one module before repeating a whole chapter build. For a slow proof,
profile the file after building its imports and inspect the largest declarations.

```bash
/usr/bin/time -p lake --log-level=error build CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S4_SCC
lake env lean --profile src/CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S4_SCC.lean \
  > /tmp/dfs-scc-profile.log 2>&1
```

Try narrowing a broad `simp` with `simp only`, factoring repeated case splits
into helpers or reducing large goals before arithmetic tactics.

## Handoff checklist

- Check `git status --short` for unintended changes.
- Record the module, dependent, chapter and test commands that passed.
- Report whether the root build ran, any skipped suites or shards, and the
  first failing module or test if a check failed.
