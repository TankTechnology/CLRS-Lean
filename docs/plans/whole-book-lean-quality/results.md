# Whole-book Lean quality results

The [six-phase plan](plan.md) covers the scope in the [edition map](../../clrs-fourth-edition-map.csv). The [section ledger](sections.csv) records 135 reviewed claims, two expository entries and ten supplementary mappings. Each main-text entry names a declaration checked through the selected inventory or a chapter trust file. The scope review identifies what the representative result actually guarantees. It makes no claim about every textbook exercise, every helper or every cost on a physical machine.

## Implemented results

| Sections | Lean entry point | What the proof establishes |
| --- | --- | --- |
| 20.4, 20.5, 22.2 | [countedDAG_correct and countedDAG_work](../../../src/CLRSLean/FourthEdition/Chapter_22/Section_22_2_SSSP_In_DAGs/Counted.lean) | On acyclic input the returned DFS order is topological and all distances are exact, including infinity. Certified sparse rows supply both passes. The charge is 4V + 2E + 1, assuming unit-cost set operations, lookups and exact arithmetic. Initial row construction, persistent copies and allocation are excluded. Acyclicity is a premise. |
| 24.2 | [executeEarly_refines and executeEarly_cut](../../../src/CLRSLean/FourthEdition/Chapter_24/Section_24_2_Edmonds_Karp/SparseExecution/EarlyStop.lean) | The first failed search supplies a minimum cut. The flow agrees with the fixed-budget run, work cannot increase, and searches equal augmentations plus one. The [isolated sink regression](../../../tests/Chapter_24_SparseExecution.lean) proves a strict saving with one search against a budget of seven. The model uses exact capacities and unit-cost indexed operations. |
| 10.1 | [ArrayQueue.trace_correct](../../../src/CLRSLean/FourthEdition/Chapter_10/Section_10_1_Simple_Array_Based_Data_Structures.lean) | From valid circular states the complete sequence of replies and final contents agrees with a bounded FIFO. One slot is reserved. Overflow and underflow reject the request and retain the state. |
| 18.3 | [PageIO.deleteFused_correct](../../../src/CLRSLean/FourthEdition/Chapter_18/Section_18_3_B_Tree_Deletion/FusedBounds.lean) | A single descent preserves validity and erases one occurrence if present. For minimum degree at least two, at most 6h + 4 page operations suffice with duplicates. In-page comparisons and allocation are excluded. The [regression](../../../tests/Chapter_18_FusedDeletion.lean) compares both output bags even when shapes differ. |
| 7.3, 9.2 | [Choices.expectation_eq_mean and replay](../../../src/CLRSLean/Probability/Traces.lean) | Completed traces have positive weights summing to one. A schedule can replay each path. The distinct-key quicksort comparison formula and the 4n expected inspection bound for selection apply to these weighted runs. Physical randomness is outside this model. |
| 14.4 | [LCSTraceback.execute_correct](../../../src/CLRSLean/FourthEdition/Chapter_14/Section_14_4_Longest_Common_Subsequence/Traceback.lean) | One execution returns an optimal common subsequence, fills (m + 1)(n + 1) cells and uses at most m + n moves plus emissions in total. The proof excludes allocation, stack costs and equality internals. |

The review also established the [sharp deterministic elevator ratio](../../../src/CLRSLean/FourthEdition/Chapter_27/Section_27_1_Waiting_For_Elevator.lean) for positive ride time below the stair time. The [KMP execution](../../../src/CLRSLean/FourthEdition/Chapter_32/Section_32_4_Knuth_Morris_Pratt/Execution.lean) reuses one computed prefix table, returns all matching shifts and bounds preprocessing plus scan control steps by 2m + 2n + 1. The charge excludes list length traversals, indexing, appends, allocation, symbol equality internals and output construction for nonempty patterns. The [Floyd–Warshall path result](../../../src/CLRSLean/FourthEdition/Chapter_23/Section_23_2_Floyd_Warshall.lean) returns an empty list for unreachable queries. Its weight theorem requires a nonempty recovered path and absence of negative cycles.

## What the checks covered at this milestone

The [subsequent section audit](../section-proof-contracts/results.md) extended this baseline from 43 to 135 sections and from 57 to 174 contracts.

| Metric | Before | After |
| --- | ---: | ---: |
| Selected theorem names and type hashes | 1,689 | 1,689 unchanged |
| Chapters with typed contracts | 20 | 34 |
| Main-text sections with typed contracts | 26 | 43 |
| Contracts with linked regressions | 20 of 34 | 57 of 57 |
| Reviewed semantic signals | 50 | 50 |

The 135 section reviews and 57 [original contracts](../section-proof-contracts/baseline.csv) serve different purposes. A review cites Lean evidence and explains the model. A contract also pins a public statement through a typed example, an axiom check and a linked regression. Several contracts can exercise different conclusions in one section. The axiom audit additionally covers private and generated project theorems.

The [repository check](../../../scripts/check_repository.py) now enforces complete section IDs, reviewed evidence, original contract ownership, chapter coverage and linked regression use. The [verification commands](plan.md#final-acceptance) rebuild the library and check the actual proofs. A successful metadata check alone cannot establish the intended mathematical meaning of an informal description.
