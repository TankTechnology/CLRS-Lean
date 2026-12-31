# Fourth-edition errata against the Lean sources

The [publisher's errata page](https://mitp-content-server.mit.edu/books/content/sectbyfn/books_pres_0/11599/e4-bugs.html) defines the severity scale. I compared the [fourth-edition data](https://mitp-content-server.mit.edu/books/content/sectbyfn/books_pres_0/11599/e4-data.json) with the Lean definitions, hypotheses and proofs in the affected sections. The snapshot contains 157 records through 2026-07-29. Filtering by edition 4 and severity at least 3 gives 23 records, including 20 at severity 3 and three at severity 4.

The table identifies each record by its starting page and line in the data. “Printing” is the first corrected printing. “Direct” links the corrected mathematical point to a formal definition or proof. “Related” means Lean addresses the topic through a different argument or a narrower model. “Outside” marks an exercise, presentation detail or model absent from the reviewed scope. This checks a specific set of corrections. It cannot establish complete correspondence with all printed claims.

| Page | Line | Severity | Printing | Scope | Finding and Lean evidence |
| ---: | ---: | ---: | ---: | --- | --- |
| 27 | 1 | 3 | 4 | Outside | §2.2 counts comparisons in `insertionSortWorstComparisons`. Its natural-number inputs impose no fixed machine word size, even at powers of two. |
| 44 | 13 | 3 | 4 | Related | §2.3 uses list recursion. `mergeSortWithCost` returns immediately on a singleton and separately handles the empty list. Exercise 2.3-2's index guard has no direct counterpart. |
| 70 | 10 | 3 | 4 | Outside | Exercise 3.3-3 corrects a cross-reference. The §3.3 identities have named declarations and do not depend on that printed equation number. |
| 73 | 4 | 4 | 4 | Outside | The withdrawn parts of problem 3-5 have no corresponding exercise entries in the selected theorem inventory. No claim of solving those parts follows from the §3.3 family review. |
| 78 | 35 | 3 | 3 | Direct | §4.1 `mulRec` makes two recursive products for each of four output blocks. `mulWork_floorRec` uses branching factor eight. |
| 94 | 35 | 3 | 4 | Outside | The deleted subproblem of exercise 4.3-1 is absent. §4.3 provides general substitution bounds such as `geometric_substitution_upper_bound`. |
| 99 | 19 | 3 | 4 | Related | §4.4 `unbalancedIntegerSpec` fixes the cutoff at two. `build_everyLeaf_le` checks the actual stopping predicate. No formula with a variable cutoff is inferred. |
| 108 | 23 | 3 | 4 | Related | §4.6 `floorDivide_allInput_masterCase1_realLogScale` requires natural branching at least one. Fractional branching with reversed inequalities falls outside that result. |
| 109 | 12 | 3 | 4 | Related | §4.5 `normalizedForcing` indexes from smaller powers toward larger ones. `master_case2_polylog_forcing` bounds terms in that order. It assumes envelopes and does not assert monotonicity of individual levels. |
| 232 | 25 | 3 | 4 | Related | §9 `four_mul_maxSideSum_le` bounds the average retained side by three quarters. A mean bound alone gives no exact probability for a good split. |
| 234 | 7 | 3 | 4 | Related | `randSelectExpectedCost_recurrence_fintype` conditions on pivot rank, and `freshRandomizedSelectExpectedComparisons_linear_bound` bounds the resulting experiment. Neither needs numbered generations from the figure. |
| 241 | 29 | 3 | 4 | Related | The small-input direction in §9.3 `clrsSelectRecurrence_linear_bound` is explicit. Its base bound applies below 50 and the recursive premise starts at 50. |
| 290 | 13 | 3 | 4 | Outside | §11.3 `multiplicationHash` uses a real multiplier and a fractional part. `multiplicationHash_lt` bounds the bucket index without imposing a machine-word multiplier range. |
| 705 | 35 | 3 | 4 | Direct | §25.1 `Matchings.IsAugmentingPath` has separate `head_unmatched` and `getLast_unmatched` fields. A matched endpoint invalidates the witness. |
| 805 | 24 | 4 | 4 | Direct | §27.3 `Schedule.phases_from_resident` accounts across phase boundaries. [OfflineLRU](../../src/CLRSLean/Experiments/OfflineLRU.lean) also charges the first compulsory miss, giving a factor of k from empty caches with no additive term. |
| 892 | 5 | 3 | 4 | Direct | §30.2 `idft` defines an explicit normalized inverse-root transform. `idft_dft` proves recovery given positive length and a primitive root in a characteristic-zero field. |
| 986 | 14 | 3 | 4 | Outside | §32.5 `suffixArray_valid` and `suffixArraySearch_mem_iff` concern suffix order and matches. There is no LCP table initialization here to compare. |
| 1031 | 26 | 3 | 4 | Related | §33.3 `gradientStep` moves from the current point using its gradient. Applying the objective to that point gives the line restriction. The code uses a supplied step size. |
| 1033 | 19 | 3 | 4 | Direct | §33.3 `gdStep_potential_le` expands the squared distance with the gradient at the iterate. The comparison point enters the difference vector and objective gap. |
| 1090 | 2 | 4 | 4 | Direct | The [replacement page](https://mitp-content-server.mit.edu/books/content/sectbyfn/books_pres_0/11599/4e-4p-p1090.pdf) raises orientation of the path. §34.5 [SelectorBudget](../../src/CLRSLean/Chapter_34/Section_34_5_NP_Complete_Problems/HamiltonianCycle/Reduction/Soundness/SelectorBudget.lean) proves `exists_endpointRealization` for both endpoint tags, using local positions 0 and 5. The typed equivalence assumes a well-formed instance. |
| 1118 | 3 | 3 | 3 | Direct | §35.3 `greedySetCover_ln_approx` includes an extra unit after rounding the logarithm of the universe size. The implementation was correct. Two source comments omitted that unit and have been corrected. |
| 1119 | 17 | 3 | 4 | Related | The bound of exercise 35.3-4 follows by specializing `greedySetCover_ln_approx` to an optimal cover. Its universal competitor statement needs only a covering subfamily. |
| 1179 | 25 | 3 | 4 | Outside | Appendix notation for string repetition has no fourth-edition chapter entry. §32 uses list lengths and concrete text offsets instead. |

## Checks that distinguish the cases

[ExperimentErrata.lean](../../tests/ExperimentErrata.lean) checks matched endpoints, one-slot paging, a trace separating LRU from the optimum, a nonempty initial cache, a one-coefficient transform, a zero gradient step and the singleton set-cover counterexample. For a universe with one element the logarithm is zero, yet its only covering set still costs one. For paging, starting with the sole requested page already resident permits a whole phase with zero misses. The empty-start premise in the strengthened theorem is essential.

Run these checks after building the current Lean sources.

```sh
lake build CLRSLean.FourthEdition CLRSLean.Experiments.OfflineLRU CLRSLean.Audit.Axioms
lake env lean tests/ExperimentErrata.lean
```

To refresh the selection, filter rows of the linked data by `row[0] == 4 and row[2] >= 3`, then compare the tuples `(row[3], row[4], row[2], row[1])` with the first four columns. Recheck amended entries independently. The source file's SHA-256 at review was `7e5274f9ea688078c5307fd997eec2b9f9d55afb6c1e285703e890cc1df23431`. This repository retains only the record locators and original assessment.
