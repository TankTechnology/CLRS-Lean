# Theorem contracts and execution proofs

The [registry](../../literate/proof-contracts.csv) now contains **368 contracts
in 135 sections**. Of those, 248 cover selected theorems and 120 cover
supplemental declarations. All 140 proposed registrations were accepted.
The three waves of proof work added another 54 contracts. All 34 chapter
targets have a proof or a composition of existing results and a test.

The implementation revision is `fe4f70da63e21039cc378b80d4c363b0c3a2a195`.
The [plan](plan.md) was committed in `c361b971ca72a8986d51ebb936326138ecedb35b`.
Its original tables record the pre-implementation assessment. Chapter 1 is
expository. This review covers the selected scope of Chapters 2–35.

## Find a result

- [Chapter outcomes](outcomes.csv) lists the proof, boundary cases, cost
  exclusions, regression files and contract IDs for each chapter. Match a
  chapter to the original [target and acceptance test](proof-tracks.csv).
- [Declaration reviews](../../audits/theorem-roles.csv) records one decision
  per qualified name. Read it with the [review scopes](../../audits/review-families.csv)
  and [semantic notes](../../audits/semantic-signals.csv).
- To trace an [original candidate](candidates.csv), join its declaration
  to the registry. The regression filename is relative to the tests directory.
  Each registration also has a typed client in the corresponding chapter
  trust file. The [maintenance guide](../../audits/semantic-review.md)
  explains how to reopen a decision.

## Ten phases

| Phase | Work completed | New contracts | Total |
| --- | --- | ---: | ---: |
| 1 | Tested 20 consequential claims across 13 sections, including failure paths and comparator choices | 5 selected + 15 supplemental | 194 |
| 2 | Covered Chapters 2–11, including thresholds, ordering, sampling and lookup | 31 + 2 | 227 |
| 3 | Covered Chapters 12–19, including tree invariants, reconstruction and cache state | 36 + 1 | 264 |
| 4 | Covered Chapters 20–29, including path witnesses, residual capacities, parallel charges and duality | 33 + 1 | 298 |
| 5 | Covered Chapters 30–35, including transform dimensions, indexing, optimization and reductions | 16 + 0 | 314 |
| 6 | Reconciled all 1,855 original names, including the 567 previously awaiting section review | 0 | 314 |
| 7 | Completed seven first-wave targets in Chapters 9, 11, 15, 18, 22, 23 and 32 | 13 | 327 |
| 8 | Completed 19 second-wave targets, including the Chapter 31 composition | 30 | 357 |
| 9 | Completed eight third-wave targets in Chapters 5, 8, 21, 26, 27, 29, 34 and 35 | 11 | 368 |
| 10 | Checked all 1,909 decisions, compiled signatures, regressions and proof references | 0 | 368 |

Totals follow chapter ownership. The finite comparison-tree client of Chapter
3's factorial bound lives in §8.1, so the registry counts it in Chapter 8.
Chapter 31 reuses `euclid-divisions` and tests both orders of the arguments.
The [chapter table](outcomes.csv) distinguishes original candidates from
later additions. No original ID was dropped, no candidate was superseded
and no chapter target remains open within its stated assumptions.

Of the 140 candidates in 82 distinct sections, 56 already had a chapter
axiom check. The remaining 84 brought the count of qualified project targets
from 546 to 630. The new proof work brought it to 684. Local test bundles
and the separate online chapter are outside this count. The LRU and three
parallel clients now have fourth-edition tests in Chapters 27 and 26.

## What the 1,909 decisions mean

| Primary evidence | Selected | Supplemental | Total |
| --- | ---: | ---: | ---: |
| Independent contract and regression | 248 | 120 | 368 |
| Dependency of a named contract | 564 | 48 | 612 |
| Existing example at a checked line | 141 | 23 | 164 |
| Shared review rationale | 567 | 0 | 567 |
| Explicit chapter trust check | 121 | 29 | 150 |
| Reviewed semantic signal | 48 | 0 | 48 |
| **Total** | **1,689** | **220** | **1,909** |

The 1,441 selected names without an independent contract still have a
review decision. A helper may be useful over a larger domain than the one
exercised by its parent. A chapter axiom check restricts the proof's dependencies.
A family explains scope. Neither gives an independent behavioral regression.
There are 134 distinct family references for 567 names across 96 sections.
The scope table includes all 135 section descriptions and 57 narrower groups.

Of 135 sections, 128 have a selected theorem as a contract. The other seven
retain supplemental interfaces for rank witnesses (§9.2), counted red-black
insertion (§13.3), source-relative Bellman–Ford (§22.1), executable DAG
relaxation (§22.2), sparse Dijkstra with isolates (§22.3), counted inversion
including singular failure (§28.2) and unique slack extension (§29.1).
The [original comparison](plan.md#seven-sections-where-a-supplemental-contract-can-remain-primary)
explains the choice for each section.

## What changed in the proofs

- **Selection.** The [measured recursion](../../../src/CLRSLean/FourthEdition/Chapter_09/Section_09_3_Selection_In_Worst_Case_Linear_Time/MeasuredSelect.lean)
  counts the insertion sorts, nested median selections and binary partition
  tests in the same run. Direct induction gives at most **60n** comparisons
  for every rank. Below 50 keys, sorting uses at most 24n and each strict
  branch has at most half the input. For larger inputs, grouping and scanning
  use at most 4n together. The two recursive lengths sum to at most
  n/5 + (7n + 12)/10. These inequalities close the recurrence independently
  of the original symbolic comparison budget. The [test](../../../tests/Chapter_09_CountedSelection.lean)
  observes 224, 226 and 243 comparisons on the last ranks at sizes 49, 50
  and 52, and 173 comparisons on 52 equal keys.
- **Offline caching and search.** A backward pass indexes the next use of
  each page. The [forward queue](../../../tests/Chapter_15_IndexedEviction.lean)
  preserves both optimal misses and the deterministic resident sequence.
  The [B-tree search](../../../tests/Chapter_18_BinarySearch.lean) returns the
  reference answer with the original page count and a logarithmic separator
  comparison bound per page. The [suffix array](../../../tests/Chapter_32_StoredIndex.lean)
  is built once for a batch, including repeated patterns.
- **Graph witnesses.** [Bellman–Ford](../../../tests/Chapter_22_CertifiedFailure.lean)
  extracts a walk from the source and a negative closed walk. Simplicity is
  unnecessary. [Floyd–Warshall](../../../tests/Chapter_23_Reconstruction.lean)
  proves that reconstruction succeeds exactly on reachable pairs under the
  no-negative-cycle premise. The [flow LP](../../../tests/Chapter_29_NetFlow.lean)
  preserves the objective when cancelling opposing arcs.
- **Other boundaries.** [External-key hashing](../../../tests/Chapter_11_ExternalKeys.lean)
  bounds final space in expectation and the probability of falling back to
  enumeration. It leaves total expected fallback time open. The
  [Cholesky cost](../../../tests/Chapter_28_Depth.lean) assumes shared
  intermediate entries and exact real operations. It is a noncomputable
  model whose correctness premise excludes singular inputs. The
  [rational Lloyd run](../../../tests/Chapter_33_Rational.lean) proves
  nonincrease for any finite number of steps. It gives no convergence rate.

## Verification and limits

The [release commands](../../audits/semantic-review.md#checks-before-a-release)
use the pinned Lean environment. The root build includes the explicit
Dijkstra dependency used by the standalone tests. The trust gate checks
69,218 theorems across 2,311 project modules, including private and generated
helpers. It permits only `propext`, `Classical.choice` and `Quot.sound`.
The public inventory has 1,689 selected names. The compiled review check
also covers the 220 supplemental names.

The semantic scan inspected 1,161 outer comparisons. It matched reviews for
39 definitionally equal comparisons and 11 repeated theorem types. Two
signals already have the contract role. The remaining 48 have the signal
role. No signal was missing a review.

The release suite contains 842 standalone files. The 160 files selected
for semantic regression overlap that suite. The proof-body checker
re-elaborates 157 linked files to check 368 uses, and 78 files to check 164
recorded example references. Negative fixtures exercise a wrong namespace,
a type-only reference, a missing parent, changed statements, changed costs
and an incorrect chapter. The manual CI workflow checks all registered
proofs on each dispatch. Its full-suite option adds the recorded examples
and all standalone shards.

A separate local diagnostic found 612 dependency paths from 141 parent
contracts in 99,792 library bodies visible from the fourth-edition import.
Generated names and shortest paths may change. These paths show references
in this build. They cannot establish logical necessity or full premise
coverage. The committed checks pin the parent identity and review inputs
without freezing these paths.

The build still reports documentation and tactic lint warnings. No new
library module emitted a warning in the final build. Machine time, memory
traffic, allocation and list traversal require separate arguments unless a
specific counter includes them. The scope excludes full textbook coverage,
website rendering, deployment and paper preparation.
