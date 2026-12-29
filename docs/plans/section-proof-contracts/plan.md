# Proof contracts for every main-text section

**Planning baseline** `43a3a83bb79c300ec0562a059a659eace9e3418b` on `codex/whole-book-reader-audit`.

**Completed in six batches.** The [results](results.md) cover all 135 theorem-bearing sections of Chapters 2–35. The [live registry](../../literate/proof-contracts.csv) retains all 57 original contracts and includes all [117 planned additions](candidates.csv). The worklist below records the original scope and acceptance criteria.

## Why the baseline left 92 sections uncovered

The [previous review](../whole-book-lean-quality/results.md) examined one representative result per section. Its contract milestone covered every theorem-bearing **chapter**. The [baseline](baseline.csv) contained 57 entries in 43 distinct sections because several sections had multiple contracts. The 92 sections outside that set already owned 1,032 of the 1,689 [selected theorems](../../clrs-theorems.csv).

A contract connects a precise claim to a specific theorem, an explicit type in a chapter trust test, an axiom check and an independent regression. Reviewing a theorem or compiling its name alone leaves these connections untested.

Use the [edition map](../../clrs-fourth-edition-map.csv) to obtain the main-text section IDs for Chapters 2–35. Check equality with the section IDs in the inventory and the verified [section reviews](../whole-book-lean-quality/sections.csv). Keep the two introductory and ten supplementary entries separate. Compare string IDs as sets, including their chapter numbers. Never infer the denominator from the current contracts.

## Decisions on scope

- **Minimum coverage** requires one primary contract for each of the 92 missing IDs. Keeping all 57 existing contracts yields 149. Every chapter still has an uncovered section at the baseline.
- **Recommended completion** adds 25 companion contracts in 23 of those sections. The proposed total is 174. Each companion tests an independent conclusion. Sections 24.4 and 26.3 each have two companions. Count each section once. Both primary and companion work must pass to finish this plan.
- **Preservation** covers all 57 existing ID, section and declaration triples, their working tests, historical import paths and the 1,689 selected theorem names, owners and type hashes. Extra chapter checks do not change the selected inventory.
- **Limits** apply to the particular results and models in the worklist. Section coverage does not certify every lemma, exercise, complexity claim or implementation detail. Keep the website, deployment, private report and branding out of this change.

## Evidence already checked

Lean resolved all 117 distinct names as theorems through the fourth-edition import, returned source locations and passed the project's transitive axiom check on each. Of these, 108 match the inventory, seven more already occur in chapter trust files and two come from the shared [Chapter 23 matrix implementation](../../../src/CLRSLean/FourthEdition/Chapter_23/MatrixExecution/Reindex.lean). A trial semantic scan including both extra names examined 1,855 declarations and reproduced the same 50 reviewed signals. These checks used the local build cache. They establish candidate availability. The [completion checks](results.md#verification) additionally cover the typed examples and the regression proof bodies.

| Baseline action | Primary | Companion | Total |
| --- | ---: | ---: | ---: |
| Keep an existing chapter axiom check | 48 | 10 | 58 |
| Add a chapter axiom check | 44 | 15 | 59 |
| Add a typed example in the accepted form | 92 | 25 | 117 |
| Inspect an apparent use in the chosen test | 54 | 6 | 60 |
| Add an explicit application in an existing file | 36 | 16 | 52 |
| Add a missing import and application | 1 | 1 | 2 |
| Create a chapter-local regression and apply the theorem | 1 | 2 | 3 |

The last four rows partition the candidates. They refer to 61 distinct test files, including 60 existing files. The scanner strips strings, comments and command lines, then looks for a short name. The 60 apparent uses require inspection of the actual theorem and its hypotheses. Several actions can share a test file. Three entries require the same new Chapter 26 file.

In the worklist, filter `role` to `primary` for one row per missing section. The proposed primary differs from the earlier review's representative in 17 sections. For example, §33.1 moves from a center update to a whole Lloyd iteration. Section 32.1 replaces an empty-pattern example as the central claim with soundness and completeness, retaining the boundary as a test. The original review remains available for comparison.

Use this read-only check from the repository root to see the remaining work at any point. It validates the current links and compares the live triples with the proposal. Full proof and compatibility checks follow below.

```sh
python3 - <<'PY'
import csv
from scripts.proof_contracts import inventory_rows, load_contracts

_, live = load_contracts()
with open("docs/plans/section-proof-contracts/candidates.csv", encoding="utf-8") as f:
    plan = list(csv.DictReader(f))
sections = {r["section_no"] for r in inventory_rows()}
covered = {r["section"] for r in live.values()}
triples = {(r["id"], r["section"], d) for d, r in live.items()}
pending = [r for r in plan
           if (r["proposed_id"], r["section"], r["declaration"]) not in triples]
print("Uncovered sections", len(sections - covered), "of", len(sections))
for b in range(1, 7):
    batch = [r for r in pending if r["batch"] == str(b)]
    print("Batch", b, "pending contracts", len(batch))
PY
```

## Delivery sequence

The counts below include all companions for the completed batches. The 43 existing sections and 57 existing contracts stay in each cumulative total.

| Batch | Chapters | Missing sections | Companions | New contracts | Cumulative sections | Cumulative contracts |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 1. Foundations and probability | 2–5 | 12 | 1 | 13 | 55 | 70 |
| 2. Heaps, sorting, selection and hashing | 6–11 | 17 | 5 | 22 | 72 | 92 |
| 3. Trees, dynamic programming, greedy methods and amortization | 12–19 | 20 | 5 | 25 | 92 | 117 |
| 4. Graphs, shortest paths, flow and matching | 20–25 | 13 | 6 | 19 | 105 | 136 |
| 5. Parallel and online algorithms, matrices, LP and transforms | 26–30 | 9 | 3 | 12 | 114 | 148 |
| 6. Arithmetic, strings, learning, complexity and approximation | 31–35 | 21 | 5 | 26 | 135 | 174 |

Start with the coverage check and the §2.1 pilot. Then prepare disjoint chapters in parallel. Give one integrator ownership of the shared CSV and checks. Integrate in batch order. Keep each section's primary and companion rows, chapter trust changes and regression applications together. Use focused local English commits. No per-algorithm approval is needed. Report any unresolved evidence with its exact failing case and continue independent work. Publication requires separate version-specific approval.

### Before batch 1

1. Extend [section validation](../../../scripts/check_section_reviews.py) and [contract validation](../../../scripts/proof_contracts.py) to calculate missing, unexpected and misassigned section IDs. The earlier chapter check and floor of 48 IDs could pass with many sections absent. Capture the 57 original triples at the planning baseline so that a removed or moved contract cannot be hidden by a replacement.
2. Use the candidate list as expected work. Derive completion by joining `proposed_id`, `section` and the fully qualified `declaration` to validated live rows. Keep the existing registry as the source of claims and test links. Reject collisions, wrong owners and extra section IDs. During integration require the baseline plus each completed batch. At close require exact section-set equality, all planned triples and all original triples. Permit additional valid contracts in covered sections.
3. Add negative fixtures to [section tests](../../../scripts/test_check_section_reviews.py) and [contract tests](../../../scripts/test_proof_index.py). Delete a section's last contract while adding an unrelated one elsewhere. Move a shared declaration, omit a companion, swap same-named theorems, and replace a proof use with a comment, `#check` or a similar identifier. Each case must fail for the intended reason.
4. Pilot §2.1. Reuse the [duplicate-key test](../../../tests/Chapter_02_DuplicateOrder.lean). Keep the existing sortedness axiom check and add the permutation check. The two example types below and the negative length example were checked in a temporary Lean file. The [chapter trust file](../../../tests/Trust/Chapter_02.lean) now pins the two results, and the standalone test checks the length counterexample.

```lean
open CLRS.Chapter02

example (xs : List Nat) : Ordered (insertionSort xs) :=
  CLRS.Chapter02.insertionSort_sorted xs

example (xs : List Nat) : (insertionSort xs).Perm xs :=
  CLRS.Chapter02.insertionSort_perm xs

example : Ordered [0, 1, 2] ∧ ¬ ([0, 1, 2] : List Nat).Perm [2, 0, 2, 1] := by
  constructor
  · simp [Ordered]
  · intro h
    have hlen := h.length_eq
    simp at hlen
```

### Batch 1

- **§§2.1, 3.2–3.3** check order and multiplicity, eventual positivity for strict comparison, and the growth hierarchy. Retain the floor example as a boundary test.
- **§§4.1–4.5, 4.7** compare ordinary and Strassen multiplication on the same nonsymmetric input. Distinguish exact powers, rounded recursion trees, substitution hypotheses and generalized recurrence assumptions.
- **§§5.1–5.2, 5.4** pin the sampling model and nonempty domains. Include the five-applicant counterexample to finite optimality of the asymptotic threshold.

### Batch 2

- **§§6.1–6.4, 7.2, 7.4** carry the active-heap invariant through repair, construction and sorting. Compare first-pivot worst-case upper bounds with the uniform-pivot comparison mean. Test duplicate keys outside the distinct-key transfer.
- **§§8.1–8.3, 9.1, 9.3** require a reachable decision-tree witness. Pair counting and radix correctness with their respective counters. Pair extrema and selection results with their bounds. Keep the modeled selection cost separate from any unproved execution equivalence.
- **§§10.2–10.3, 11.1–11.4** distinguish first-match search, deletion of all copies and ordered forest encoding. Check absent queries, family assumptions and non-full occupancy. Preserve the reviewed alias in §11.4 and exercise the failed-search interpretation.

### Batch 3

- **§§12.1–12.2, 13.1, 13.3** test ordered lookup, missing-key neighbors, both extremes, shape-only height bounds and duplicate insertion. A trust file alone cannot serve as the §13.1 regression.
- **§§14.1–14.3, 14.5, 15.1–15.3** separate table values from optimal plans and objective values from construction costs. Exercise both interval clients. Add the `HeapExecution` import to [the chapter-local Huffman test](../../../tests/Chapter_15_3_Textbook.lean). Keep [the nested regression](../../../tests/Chapter_15/HeapHuffman.lean) in the full suite.
- **§§16.1–16.3, 17.1–17.2, 18.2, 19.1–19.3** check initial credit, potential changes, cache validity, repeated B-tree keys and partition preservation before and after compression. Use the real operation counters with their stated premises.

### Batch 4

- **§§20.2–20.3, 21.1, 22.4–22.5** connect counted BFS to the returned state, classify loops and test tied cut edges. Distinguish global cycle assumptions from source reachability.
- **§§23.1–23.2** check distance correctness on the same stored matrices as the squaring counter and negative-diagonal scan. Add `fasterOn_shortest` and `cycleFloydOn_shortest` to Chapter 23 trust. Retain the unreachable-path regression.
- **§§24.1, 24.3–24.5, 25.1–25.2** test directed cut bounds, integral decoding, push and relabel invariants, terminal maximality, and the initialized execution cost. Separate stability from proposer optimality and perfectness.

### Batch 5

- **§§26.1, 26.3, 27.2** exercise processor positivity, a nonuniform fork, uneven parallel merging and the comparator's initial inversion term. Extend [the Chapter 26 test](../../../tests/Chapter_26_UnbalancedSpawn.lean) and create `tests/Chapter_26_ParallelMerge.lean` for value, work and span. Keep historical Chapter 27 import tests intact.
- **§§28.1, 28.3, 29.1–29.2** distinguish a pivot swap from singularity and existence from uniqueness. Separate certification of an LP optimum from computing it. Exact-field results carry no numerical stability claim.
- **§§30.1–30.2** check trailing zeros, the empty coefficient vector and the positive-length primitive-root hypothesis for inversion.

### Batch 6

- **§§31.1, 31.3–31.8** pin the existing arithmetic interfaces, admissible inputs and probability assumptions. Limit key-related checks to functional correctness.
- **§§32.1–32.3, 32.5** check soundness and completeness, collision confirmation, text-alphabet coverage and the terminal empty shift. Apply both cached matchers' results by qualified name.
- **§§33.1–33.2** check a complete Lloyd iteration and a regret bound against a fixed expert. Exercise zero horizons and unused centers. Do not infer global convergence from a nonincreasing objective.
- **§§34.1–34.4, 35.1–35.4** test decider closure, bounded certificates and reduction composition. Keep the public CLIQUE result and the serialized membership equivalence distinct. Check feasible comparators, metric assumptions, rounding and the independent random-clause objective.

## Completion rule for each row

1. Read the source at the baseline location in [candidates.csv](candidates.csv). Confirm the statement and its actual fourth-edition owner. The `source` field is a navigation hint at this revision. Resolve by fully qualified name after edits. The trust filename follows the fourth-edition chapter even when a namespace uses older numbering.
2. State the full theorem type in an explicit Lean `example` in the listed trust file. Use the fully qualified declaration after `:=`. Keep exactly one matching `#assert_axioms` in that chapter. Exclude inferred-type aliases, weakened specializations and new assumptions that supply the conclusion.
3. In the proposed regression file under `tests/`, apply the target to a meaningful instance and check the boundary in `regression_case`. For abstract results, instantiate a client or prove that omitting a premise admits a counterexample. For computations, compare returned values or measured counters. Keep side claims tied to their own theorem. A test of the implementation alone does not establish use of the target.
4. Record `id,section,declaration,claim,assumptions,model,cost,regression` in the [live registry](../../literate/proof-contracts.csv). Split the proposed claim into those fields after checking the type. Explain exclusions or why a cost claim is inapplicable. Separate the source theorem, type test and regression so a change to one can reveal drift in another.
5. Require qualified uses where short names collide. The two `executePlan_correct` theorems in §§14.2 and 14.5 share a test file. The `execute_correct` theorems in §§32.2, 32.3 and 35.4 have different premises. For these cases check the namespace-qualified application in the test, elaborate it and add a negative fixture for swapping names. A lexical match alone cannot establish semantic relevance.
6. If the theorem fails to imply the advertised result, record the missing implication, narrow the wording to its proven domain and prove any required bridge before closing the row. Preserve ordinary compatibility imports. A failed, skipped or misassigned row keeps the batch open.

## Verification and handoff

Run the modified trust and regression files first. At each batch boundary run the repository checks, the relevant chapter trust range and the linked tests. Use `--prebuilt` only after the required imports have been built. The [Lean workflow](../../workflows/lean-fast-verification.md) covers individual files and test selection.

```sh
.venv/bin/python scripts/check_repository.py
python3 scripts/check_section_reviews.py
lake build CLRSLean CLRSLean.FourthEdition.Chapter_23.Section_23_3_Johnsons_Algorithm.DijkstraCore
python3 scripts/check_v1_trust_gate.py
lake env python3 scripts/check_lean_tests.py --review --prebuilt
lake env python3 scripts/check_contract_uses.py --jobs 4 --report /tmp/clrs-contract-uses.csv
lake env python3 scripts/check_lean_tests.py --all --prebuilt
python3 scripts/check_semantics.py --report /tmp/clrs-contract-semantics.csv
git diff --check 43a3a83bb79c300ec0562a059a659eace9e3418b HEAD
```

Derive the final counts from actual files. The proposed mapping predicts 92 distinct linked files and 95 files in the review selection, including independent boundary cases. The full suite must still include every standalone test. Reconcile all selected names, owners and type hashes with the baseline. Require zero missing sections, missing planned triples, lost baseline contracts, stale reviews, unreviewed signals or failing tests. Review changed warnings and any new semantic signals individually.

Deliver a single local report with the exact head, complete diff, coverage by chapter, new or retained limitations and test logs. A plan, a temporary probe or a passing metadata check never marks a row complete.
