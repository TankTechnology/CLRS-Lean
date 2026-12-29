# Proof contracts across 135 sections

All 135 theorem-bearing sections of the fourth edition now have at least one
[proof contract](../../literate/proof-contracts.csv). The [six batches](plan.md)
added 92 primary results and 25 companion results to the 57 [original contracts](baseline.csv).
The resulting 174 contracts link to 92 different Lean regression files. The count
of files happens to equal the number of previously uncovered sections. Several
contracts can share a test file.

The scope is Chapters 2–35 of the [edition map](../../clrs-fourth-edition-map.csv).
Chapter 1 has two expository sections. Ten supplementary mappings are tracked
separately. Of the 174 contracted declarations, 127 are in the
[selected inventory](../../clrs-theorems.csv) and 47 are supplemental chapter checks.
The inventory retains all 1,689 names, section assignments and type hashes.
The work adds tests of existing results without changing the library algorithms.

## What changed

| Batch | Chapters | Added sections | Added companions | Added contracts | Sections covered | Contracts |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | 2–35 | — | — | — | 43 | 57 |
| 1 | 2–5 | 12 | 1 | 13 | 55 | 70 |
| 2 | 6–11 | 17 | 5 | 22 | 72 | 92 |
| 3 | 12–19 | 20 | 5 | 25 | 92 | 117 |
| 4 | 20–25 | 13 | 6 | 19 | 105 | 136 |
| 5 | 26–30 | 9 | 3 | 12 | 114 | 148 |
| 6 | 31–35 | 21 | 5 | 26 | 135 | 174 |

The [worklist](candidates.csv) identifies each new declaration, its role and
the boundary example to inspect. All 117 additions have typed chapter examples.
Fifty-eight already had an axiom check and 59 received one. The two new names
in the semantic scan are the distance theorems for the stored matrices in
[Chapter 23](../../../tests/Trust/Chapter_23.lean).

| Example | What the regression distinguishes |
| --- | --- |
| [Insertion sort](../../../tests/Chapter_02_DuplicateOrder.lean) | A sorted list can be missing a duplicate. The two contracts check order and multiplicity independently. |
| [Chaining](../../../tests/Chapter_11_QueryAssumptions.lean) | An explicit finite universal family makes the absent-query bound testable with repeated keys. |
| [Interval plans](../../../tests/Chapter_14_IntervalExecution.lean) | Matrix-chain and optimal search tree plans have different objectives despite sharing the name `executePlan_correct`. |
| [All-pairs distances](../../../tests/Chapter_23_MatrixExecution.lean) | The tests distinguish an unreachable pair, a negative edge and a negative cycle. The distance theorems require absence of negative cycles. |
| [Parallel merge sort](../../../tests/Chapter_26_ParallelMerge.lean) | An uneven input with duplicate keys exercises order, permutation, work and span on one run. |
| [Cached matching](../../../tests/Chapter_32_CachedExecution.lean) | Every hash collides modulo one. Literal confirmation recovers the two hits. A missing alphabet symbol affects DFA correctness assumptions while leaving the transition count intact. |

## By chapter

Each chapter number links to the file that checks the Lean statements. The
last column lists the sections added in this effort. Counts in the middle
columns include the original results.

| Chapter | Topic | Covered / in scope | Contracts | Newly covered sections |
| --- | --- | ---: | ---: | --- |
| [2](../../../tests/Trust/Chapter_02.lean) | Getting Started | 3 / 3 | 5 | 2.1 |
| [3](../../../tests/Trust/Chapter_03.lean) | Characterizing Running Times | 3 / 3 | 3 | 3.2, 3.3 |
| [4](../../../tests/Trust/Chapter_04.lean) | Divide-and-Conquer | 7 / 7 | 7 | 4.1, 4.2, 4.3, 4.4, 4.5, 4.7 |
| [5](../../../tests/Trust/Chapter_05.lean) | Probabilistic Analysis and Randomized Algorithms | 4 / 4 | 4 | 5.1, 5.2, 5.4 |
| [6](../../../tests/Trust/Chapter_06.lean) | Heapsort | 5 / 5 | 5 | 6.1, 6.2, 6.3, 6.4 |
| [7](../../../tests/Trust/Chapter_07.lean) | Quicksort | 4 / 4 | 6 | 7.2, 7.4 |
| [8](../../../tests/Trust/Chapter_08.lean) | Sorting in Linear Time | 4 / 4 | 6 | 8.1, 8.2, 8.3 |
| [9](../../../tests/Trust/Chapter_09.lean) | Medians and Order Statistics | 3 / 3 | 6 | 9.1, 9.3 |
| [10](../../../tests/Trust/Chapter_10.lean) | Elementary Data Structures | 3 / 3 | 4 | 10.2, 10.3 |
| [11](../../../tests/Trust/Chapter_11.lean) | Hash Tables | 5 / 5 | 5 | 11.1, 11.2, 11.3, 11.4 |
| [12](../../../tests/Trust/Chapter_12.lean) | Binary Search Trees | 3 / 3 | 4 | 12.1, 12.2 |
| [13](../../../tests/Trust/Chapter_13.lean) | Red-Black Trees | 4 / 4 | 4 | 13.1, 13.3 |
| [14](../../../tests/Trust/Chapter_14.lean) | Dynamic Programming | 5 / 5 | 7 | 14.1, 14.2, 14.3, 14.5 |
| [15](../../../tests/Trust/Chapter_15.lean) | Greedy Algorithms | 4 / 4 | 5 | 15.1, 15.2, 15.3 |
| [16](../../../tests/Trust/Chapter_16.lean) | Amortized Analysis | 4 / 4 | 4 | 16.1, 16.2, 16.3 |
| [17](../../../tests/Trust/Chapter_17.lean) | Augmenting Data Structures | 3 / 3 | 4 | 17.1, 17.2 |
| [18](../../../tests/Trust/Chapter_18.lean) | B-Trees | 3 / 3 | 3 | 18.2 |
| [19](../../../tests/Trust/Chapter_19.lean) | Data Structures for Disjoint Sets | 4 / 4 | 5 | 19.1, 19.2, 19.3 |
| [20](../../../tests/Trust/Chapter_20.lean) | Elementary Graph Algorithms | 5 / 5 | 9 | 20.2, 20.3 |
| [21](../../../tests/Trust/Chapter_21.lean) | Minimum Spanning Trees | 2 / 2 | 2 | 21.1 |
| [22](../../../tests/Trust/Chapter_22.lean) | Single-Source Shortest Paths | 5 / 5 | 6 | 22.4, 22.5 |
| [23](../../../tests/Trust/Chapter_23.lean) | All-Pairs Shortest Paths | 3 / 3 | 7 | 23.1, 23.2 |
| [24](../../../tests/Trust/Chapter_24.lean) | Maximum Flow | 5 / 5 | 9 | 24.1, 24.3, 24.4, 24.5 |
| [25](../../../tests/Trust/Chapter_25.lean) | Matchings in Bipartite Graphs | 3 / 3 | 4 | 25.1, 25.2 |
| [26](../../../tests/Trust/Chapter_26.lean) | Parallel Algorithms | 3 / 3 | 6 | 26.1, 26.3 |
| [27](../../../tests/Trust/Chapter_27.lean) | Online Algorithms | 3 / 3 | 3 | 27.2 |
| [28](../../../tests/Trust/Chapter_28.lean) | Matrix Operations | 3 / 3 | 4 | 28.1, 28.3 |
| [29](../../../tests/Trust/Chapter_29.lean) | Linear Programming | 3 / 3 | 3 | 29.1, 29.2 |
| [30](../../../tests/Trust/Chapter_30.lean) | Polynomials and the FFT | 3 / 3 | 3 | 30.1, 30.2 |
| [31](../../../tests/Trust/Chapter_31.lean) | Number-Theoretic Algorithms | 8 / 8 | 8 | 31.1, 31.3, 31.4, 31.5, 31.6, 31.7, 31.8 |
| [32](../../../tests/Trust/Chapter_32.lean) | String Matching | 5 / 5 | 8 | 32.1, 32.2, 32.3, 32.5 |
| [33](../../../tests/Trust/Chapter_33.lean) | Machine-Learning Algorithms | 3 / 3 | 3 | 33.1, 33.2 |
| [34](../../../tests/Trust/Chapter_34.lean) | NP-Completeness | 5 / 5 | 6 | 34.1, 34.2, 34.3, 34.4 |
| [35](../../../tests/Trust/Chapter_35.lean) | Approximation Algorithms | 5 / 5 | 6 | 35.1, 35.2, 35.3, 35.4 |
| **Total** | **34 chapters** | **135 / 135** | **174** | **92 sections** |

## Verification

The [verification guide](../../audits/semantic-review.md) gives the commands and
explains the limits of each check. The results below refer to the local build
using the pinned Lean toolchain and cached dependencies.

- All 316 repository unit tests passed. The [section check](../../../scripts/check_section_reviews.py) reconciled the
  edition map, inventory and review ledger. All 57 original and 117 planned
  triples of ID, section and declaration were present. There were no missing
  or unexpected main-text sections.
- The [proof dependency check](../../../scripts/check_contract_uses.py) found
  170 direct references and four paths through local helpers in elaborated
  regression examples. The latter cover heap repair, list deletion, forest
  union and suffix membership. Each path ends at the exact registered declaration.
- All 95 files in the review selection and all 777 standalone Lean files passed.
  The review selection contains the 92 linked files and three additional
  boundary tests. It is a subset of the standalone suite.
- The chapter trust tests passed. The project axiom audit checked 67,946
  theorems in 2,276 modules. The semantic scan covered 1,689 selected theorems
  and 166 supplemental declarations. All 50 signals matched existing reviews
  with no stale or unreviewed entries.
- The standalone tests and chapter trust files produced no warnings. Lake
  replayed existing library warnings, chiefly documentation and tactic lint
  messages. The library source was unchanged.

## Reading the result

Section coverage measures whether each section has a checked representative
claim. It leaves many individual lemmas, exercises and implementation details
outside the registry. For example, the selection budget in §9.3 and the
returned rank certificate have separate contracts. Their conjunction alone
does not identify the budget with a measured implementation trace. Likewise,
§33.1 checks one nonincreasing Lloyd iteration without asserting global
optimality. The assumptions and cost fields in the registry specify these
limits per result.

The [theorem-level review plan](../theorem-contract-depth/plan.md) separates
the selected inventory from supplemental results and lists proposed contracts
and further proof work for each chapter.
