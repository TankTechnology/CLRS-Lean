# Whole-book Lean quality plan

**Baseline** `f3471557a7ffc83f7b95b81e60b64b40a8fb5e76` on `codex/whole-book-reader-audit`.

**Deliverable** One locally verified revision with a section-by-section account of what the Lean results establish, six strengthened proof families and regression coverage for the public claims. [The worklist](sections.csv) gives each mapped section its own review question. The [completion report](results.md) summarizes the checked results and model limits. Baseline counts remain in the ledger for comparison.

## How to run the plan

Use one continuous work queue. Complete a verified change, save a focused English commit, then take the next ready item. Resolve routine proof design, test selection, refactoring and compatibility choices locally. At each phase boundary report completed evidence, unresolved findings and the next work. These reports require no response.

Priority goes to a false scope claim, a broken proof or a failing test anywhere in the book. Reproduce it, add a regression, fix it, and resume the queue. If a proof stalls, isolate the missing lemma and a minimal example, work on an independent item and return to it. A blocked required proof keeps the overall result open. A counterexample requires a corrected statement and an explicit account of the original goal. Never add the intended conclusion as a hypothesis to close an item.

Keep the current Lean version, public imports and existing selected theorem types stable where possible. Prefer shared lemmas, a single implementation and compatible exports. Keep the private report, branding, HTML rendering and deployment out of scope. No remote publication is part of this plan.

## Scope and sequence

The [edition map](../../clrs-fourth-edition-map.csv) contains 147 rows. Chapter 1 is expository. The [selected inventory](../../clrs-theorems.csv) contains 1,689 theorems in 135 main-text sections across Chapters 2–35. Theorem 24.6 belongs to §24.2 despite its separate module. The [ten supplementary entries](../../clrs-online-material.csv) have their own ledger. Their theorem counts stay separate.

| Phase | Primary work | Sections to review | Selected at baseline | Required exit |
| --- | --- | ---: | ---: | --- |
| 1 | Evidence, tooling and Chapter 1 | 2 expository | 0 | Verify scope, repair 14 regression links, enforce linked evidence for new contracts |
| 2 | Graphs, Chapters 20–25 | 23 | 215 | Counted DAG shortest paths and a terminating maximum-flow run with a cut |
| 3 | Data structures, Chapters 6, 10, 12, 13, 16–19 | 29 | 569 | Circular queue traces and duplicate-safe B-tree deletion |
| 4 | Foundations, sorting and sampling, Chapters 2–5, 7–9, 11 | 33 | 447 | A finite probability law shared by quicksort and selection |
| 5 | Dynamic programming, greedy methods, parallel and online algorithms, matrices, LP and FFT, Chapters 14–15, 26–30 | 24 | 292 | Reconstruct an optimal LCS from the counted table |
| 6 | Chapters 31–35, supplementary scope and integration | 26 plus 10 supplementary | 166 | All rows reviewed, no open required proof or blocking defect, full verification |

Start phase 1 first. The graph work uses the Chapter 20 finish stack before the Chapter 22 solver. Maximum flow, queue traces, B-tree deletion, the probability law and LCS can proceed independently once the evidence format is settled. Reuse the Chapter 21 minimum-spanning-tree result when reviewing §35.2, and compare §§15.4 and 27.3 in the same pass. Complete the final integration checks after all changes have landed locally.

## 1. Establish the evidence baseline

- Reconcile the worklist with the edition map, inventory, [contracts](../../literate/proof-contracts.csv) and [review ledger](../../audits/semantic-signals.csv). The baseline has 34 contracts in 26 sections and 20 chapters. Twenty contracts name regression files. A missing link alone says nothing about whether a test exists.
- Inspect the 14 outstanding contract IDs below. Reuse a test if it exercises the claim. Otherwise add a boundary example or a typed specialization. A bare name check is insufficient. Run the linked selection and verify that it executes the intended cases.
- Extend the existing contract and repository checks to catch missing links, wrong chapter ownership, duplicate or missing section IDs and unsupported completion markers. Add negative fixtures. Reuse the existing semantic scan for stale and unreviewed signals. Its 50 baseline signals already have reviews.
- Confirm §§1.1–1.2 remain expository. Do not create artificial theorem targets for them.

| Chapter | Existing contract IDs without a regression link | Regression focus |
| --- | --- | --- |
| 2 | `insertion-lines`, `insertion-maximum`, `merge-work` | Supplied counts, attained descending maximum, uneven split |
| 4 | `power-leaves` | Base depth and an exact power |
| 7 | `partition-pivot`, `lomuto-segment` | Tied pivots, nonzero start, unchanged exterior |
| 20 | `singleton-cycle`, `dag-cycles`, `component-filter`, `finish-stack`, `linear-scc`, `scc-partition` | Loop, disconnected DAG, isolated vertex and a nontrivial component |
| 26 | `parallel-product`, `padded-product` | Admitted dimensions of each entry point, including zero and odd sizes for padding |

## 2. Make graph results follow the counted run

### DAG shortest paths, §§20.4–20.5 and 22.2

[The current proof](../../../src/CLRSLean/FourthEdition/Chapter_22/Section_22_2_SSSP_In_DAGs.lean) takes a supplied order. Its separate work formula excludes order construction. Use [the counted finish stack](../../../src/CLRSLean/FourthEdition/Chapter_20/Section_20_5_Strongly_Connected_Components/LinearDFS.lean) and [certified outgoing rows](../../../src/CLRSLean/FourthEdition/Chapter_22/Section_22_3_Dijkstra/SparseRows.lean).

1. Prove that forgetting weights preserves adjacency, vertices and acyclicity. Derive a duplicate-free complete topological order from the finish stack on a DAG. Avoid an uncounted sort or all-pairs edge scan.
2. Return the order, distance labels and counters. Prove the sparse relaxation pass agrees with `dagRelax` on that order. Derive `IsShortestDist` for every target without a caller-supplied order.
3. Bound the combined charged work by a linear expression in vertices and edges. Include order construction, initialization and row traversal. Identify any input preparation supplied by the caller and the unit-cost assumptions.
4. Test an isolated source, unreachable targets, negative edges and two legal orders. Show that a cycle violates the acyclicity premise. Only advertise cycle rejection if an explicit detector is proved.

### Edmonds–Karp, §§24.1–24.3

[The current sparse loop](../../../src/CLRSLean/FourthEdition/Chapter_24/Section_24_2_Edmonds_Karp/SparseExecution/Execution.lean) can repeat a failed search. Retain its polynomial bound as a termination argument.

1. Preserve the first unsuccessful BFS state. Establish agreement with the old flow for the same prepared input and deterministic path choices. Make the fuel-exhaustion branch unreachable on valid inputs.
2. Return the reachable source side of a cut from that search. Prove source inclusion, sink exclusion, feasibility and equality of cut capacity and flow value. Charge any extra extraction work.
3. Prove searches equal augmentations plus one, keep the polynomial bound and cover zero positive arcs separately. Test no path, saturation, reverse residual updates and isolated vertices. Preserve matching consumers.

## 3. Carry representation invariants through full operations

### Circular FIFO, §10.1

[The array queue](../../../src/CLRSLean/FourthEdition/Chapter_10/Section_10_1_Simple_Array_Based_Data_Structures.lean) reserves one slot. Define its logical sequence from head to tail. Show that a successful enqueue appends, a successful dequeue returns the oldest element and drops exactly one item, and failures agree with the bounded list model. Lift these laws to finite mixed traces with explicit failure handling. Test multiple wraps, stale cells, empty and full, capacity one and invalid zero capacity.

### B-tree deletion, §§18.1–18.3

[Existing bounds](../../../src/CLRSLean/FourthEdition/Chapter_18/Section_18_1_B_Tree_Model/PageIO/DeletionBounds.lean) give at most `8h + 9` page operations for unique keys. For multisets the auxiliary bound is `(h + 1)²`. [A height-two example](../../../tests/Chapter_18_PageIO.lean) uses three helper reads. It refutes the bound of one helper read per level for the old run. It does not establish quadratic growth.

Fuse extraction of an extreme key with its removal. Prove occupancy, order, equal leaf depth and removal of one occurrence, with bag preservation when absent. Include borrowing, merging, root contraction and replacement reads in a bound `a*h + b` for all well-formed inputs of minimum degree at least two, without a uniqueness premise. Compare output bags and validity even when shapes differ. Retain the old example and add repeated internal keys, both extraction directions and root shrinkage. State excluded allocation and in-page costs.

## 4. Connect randomized runs to their distributions

For [finite choices](../../../src/CLRSLean/Probability/Choices.lean), define a finite distribution on completed traces. Prove nonnegative weights, total mass one, agreement between weighted evaluation and `Choices.mean`, and a replay theorem relating a supported trace to `Choices.run`. Node arities may depend on earlier choices. Repeated outputs retain the contributions of all paths.

Instantiate the result for the indexed quicksort comparison count and the positional selection inspection count. Preserve the distinct-key condition for the quicksort mean and the repeated-key behavior of selection. Test unequal branch depths, all-equal slices, a singleton and invalid ranks. Use exact rational expectations on small trees. Check §§5.3, 8.4 and 11.5 against their own sampling and fallback assumptions before sharing any additional machinery. Physical random-number generation remains outside the model.

## 5. Connect optimal values to returned witnesses

[The rolling LCS implementation](../../../src/CLRSLean/FourthEdition/Chapter_14/Section_14_4_Longest_Common_Subsequence.lean) computes the length with a cell counter. The legacy witness reconstruction calls a recursive length oracle.

Add a separate table of stored choices. Prove that following it produces a subsequence of both inputs whose length equals the optimal tabulated length. Charge the actual table construction and at most `m + n` traceback moves. State indexing and output cost assumptions. Preserve the rolling length-only entry point. Test empty, disjoint, repeated and tied inputs. Accept any optimal witness when several exist.

Review reconstruction against §§14.2 and 14.5. Check that offline and online caching compare the same requests and charge misses. Separate parallel work from span, exact matrix operations from numerical error, and certificate checking from computing an optimizer. The worklist supplies the individual questions.

## 6. Close coverage and verify the revision

Review the remaining 26 sections and reconcile all ten supplementary records with their source mappings. Use functional correctness for number-theory interfaces, explicit matching conventions for strings, horizon and domain assumptions for optimization, encoding and witness conditions for reductions, and the objective and cost model for approximation guarantees.

### Review protocol for every phase

For each worklist row, read the main claim, Lean statement, proof dependencies, caller and regression. Identify the central obligation and check whether it is a specification, invariant, returned result, execution cost, expected bound, certificate or mathematical implication. The baseline counts and IDs stay fixed. Update `status` and `evidence` as work proceeds.

- `planned` and `active` denote work awaiting a conclusion. `blocked` records a precise missing lemma or counterexample and the next action.
- `verified` requires a qualified declaration, assumptions, the model, an applicable regression or typed example and a source or test reference. For costs, record the charged operations and exclusions. For purely mathematical claims, state why a runtime check is inapplicable.
- `scoped` requires a reason and a source reference for expository material, a supplementary mapping or an explicit limit of the represented claim. An unsupported public claim must be repaired before closure. A required proof track cannot pass on a scoped entry alone.

Keep long evidence in existing contracts, tests and audit notes. Use stable references in the CSV. For every new public proof family add a typed example, `#assert_axioms`, a contract and a linked regression. Update source scope notes, relevant ledgers and compatibility exports in the same change. Keep independent phases moving while blocked items are open.

### Final acceptance

| Check | Required evidence |
| --- | --- |
| Scope | 135/135 main-text sections reviewed, 2/2 introduction entries confirmed, 10/10 supplementary mappings reconciled. No pending or blocked row. |
| Stronger results | All six proof families above meet their specific acceptance tests. No strengthening by hidden input or assumed conclusion. |
| Contract coverage | Preserve the original 34 contracts and cover all 34 theorem-bearing chapters. Add at least one representative contract in each of Chapters 3, 5, 8, 10, 12, 16, 19, 24, 29, 30, 31, 32, 34 and 35. This gives a floor of 48 contracts. Every contract has a relevant linked test. |
| Compatibility | Account for every change to the 1,689 baseline names, modules and type hashes. Keep existing callers working. Review new warnings, assumptions, exemptions and all semantic signal changes. |
| Verification | Clean repository checks, full library build, trust and axiom checks, no stale or unreviewed signals, full standalone tests and a reproducible evidence report at the same revision. |

During development, build the affected modules and direct consumers, then run chapter and linked tests using the [Lean workflow](../../workflows/lean-fast-verification.md). Use the full trust command at integration so both project and chapter checks run.

```sh
.venv/bin/python scripts/check_repository.py
lake build CLRSLean
python3 scripts/check_v1_trust_gate.py
lake env python3 scripts/check_lean_tests.py --review --prebuilt
lake env python3 scripts/check_lean_tests.py --all --prebuilt
python3 scripts/check_semantics.py --report /tmp/clrs-lean-quality.csv
git diff --check f3471557a7ffc83f7b95b81e60b64b40a8fb5e76 HEAD
```

Report the exact base and head, full diff, test results, remaining limitations and any work excluded from the claims. If publication is requested, prepare one review package with the exact target repository and branches, PR title and body, intended remote actions and PR state. Wait for explicit approval of that version and those operations before any push or PR action.
