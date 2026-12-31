# Individual review of selected family statements

[Decisions](decisions.csv) records one assessment per selected declaration with the role `family`. This snapshot covers **567 declarations in 134 families and 96 sections**. It is a second review of the same inventory. The original theorem roles and the number of typed proof contracts are unchanged.

I inspected the elaborated propositions in the imported fourth-edition environment, including premises, quantifiers, output types and inequalities. I compared them with the [section and family scopes](../review-families.csv) and existing test references. For sensitive cases I also checked definitions and applied the results in [Lean examples](../../../tests/FamilyReviewBoundaries.lean). The [printed-errata review](../printed-errata.md) is a separate, narrower comparison with publisher corrections.

| Decision | Count | Reading |
| --- | ---: | --- |
| `support` | 341 | Retain as a local identity, invariant, projection or proof step. |
| `model` | 139 | Preserve a particular cost unit, domain, model assumption or logical limitation in claims that use this result. |
| `candidate` | 49 | A separate client check would be useful. The row states which distinction it should protect. |
| `priority` | 6 | Start with these public implications and cost boundaries when adding independent contracts. |
| `tested` | 32 | A named example line exercises this declaration in the new regression file. The 27 examples span 24 sections. |

A priority indicates risk of overstatement. A tested statement still has every limitation listed in its boundary note. Formal promotion to a contract would require a separately registered claim, typed trust check and linked proof use.

## Findings that changed the work

- **§3.3** The nested floor and ceiling identities quantify over all natural divisors. Lean gives division by zero a value. The shared scope previously imposed a nonzero premise. The revised scope and the eight affected review hashes now match the declarations. The examples exercise a zero divisor in each position.
- **§§6.5–9.3** An active heap can be shorter than its backing list. Deletion can leave a duplicate root in inactive storage. Tests check a nonroot deletion with a suffix, insertion at capacity and beyond it, a duplicated pivot, charged counting and radix passes, and grouping with four trailing values.
- **§7.4** `expectedRunningTime` is defined as expected comparisons. Its singleton value is zero. A separate argument is needed to account for invocation overhead, partition traversal or allocation.
- **§14.4** `lcsTable_reconstruction_optimal` proves a length comparison. On inputs `[1]` and `[1]`, the candidate `[2]` satisfies the optimal length but fails the common-subsequence condition. The test proves both facts. Use `lcsCertificate_of_table_reconstruction` with a feasibility witness for a complete reconstruction claim.
- **§16.1** `aggregate_bound_of_prefix_bound` passes through its hypothesis. `bitFlipsForIncrement` always charges two. The chapter also has a genuine executable trace upper bound. [Aggregate](../../../src/CLRSLean/Experiments/Aggregate.lean) now derives finite-prefix inequalities from local ones and proves an exact identity between measured trace flips, the initial and final one-bit counts, and the charge. Eight increments from empty flip 15 bits against a budget of 16. A single increment from three set bits flips four. [Tests](../../../tests/FamilyReviewAggregate.lean) cover both.
- **§16.4** The three first-pass amortized bounds retain the final potential on the right. For the sharper size model use `tableOp_amortized_le_three` and `trace_amortized_le`. These count logical work and exclude allocator time.
- **§§15.4 and 27.3** The [offline LRU comparison](../../../src/CLRSLean/Experiments/OfflineLRU.lean) combines the indexed farthest-in-future optimum with the legal schedule relation. Starting empty at positive capacity k gives `OPT ≤ LRU ≤ k · OPT` on the same request list, including an empty list. The proof uses the compulsory first miss. The [errata tests](../../../tests/ExperimentErrata.lean) show why a nonempty initial cache changes the phase argument.

## Follow-up on all six priority decisions

[FamilyReviewPriority.lean](../../../tests/FamilyReviewPriority.lean) exercises each priority declaration in a kernel-checked proof and checks its axioms. These follow-up cases preserve the original six priority decisions and remain separate from the 32 rows marked `tested`.

| Section | Declaration suffix | What the client establishes |
| --- | --- | --- |
| 15.4 | `exists_fully_agreeing_trace` | From residents {0, 1} and requests [2, 0], full agreement keeps page 0 across the first miss and strictly improves on evicting it. This is a legal trace witness. |
| 21.2 | `ArrayPrim.execute_correct` | Starting at vertex 1 of a two-vertex graph, the run selects the sole zero-weight edge. The trace and component coverage both apply to this run. |
| 21.2 | `ArrayPrim.execute_cost_bound_vertices` | The same run uses 18 cell operations within a bound of 24. With only one listed vertex in a two-slot representation, 9 operations exceed the proposed bound of 7. Full vertex coverage matters. |
| 21.2 | `StatefulKruskal.totalWork_le_forty_mul_edge_log` | Scanning the single edge twice meets both numerical premises. The one-edge tree fails the length premise. Three vertices and three entries meet the length premise but fail the inverse-Ackermann threshold. |
| 25.3 | `Problem.innerLoop` | On a single edge of weight 7, augmentation from zero labels gives a perfect optimal matching with feasible labels summing to 7. This witnesses a necessary label change and leaves the concrete update sequence unspecified. |
| 27.3 | `caching_no_c_competitive` | At capacity two, the flushing policy misses on all eight adversarial requests. A legal offline schedule has at most seven misses on the same list. This is a finite comparison. |

## Reproducing the evidence

```sh
python3 scripts/check_family_review.py
python3 -m unittest scripts.test_check_family_review
lake build CLRSLean.FourthEdition CLRSLean.Experiments.Aggregate CLRSLean.Experiments.OfflineLRU CLRSLean.Audit.Axioms
lake env python3 scripts/check_family_review.py --lean
lake env lean tests/FamilyReviewAggregate.lean
lake env lean tests/ExperimentErrata.lean
```

For a side-by-side review, add `--statements /tmp/review-with-types.csv` to the compiled check, using a fresh output path. It exports each full proposition with the corresponding decision. The checker compares defining modules and type hashes, then verifies that the linked examples use the designated theorem in their elaborated proof bodies. It does not judge the mathematical adequacy of a test or compare every declaration with a printed theorem.

The `prior_mention` column records exact qualified names in other tests outside the `FamilyReview` files, ignoring comments and strings. A code line takes precedence over a line starting with a Lean command. In this snapshot, 195 names had command mentions only, seven had a code mention and 365 had no exact match. Open namespaces, field notation and shortened names can hide additional uses. These lexical counts cannot establish proof coverage.

The metadata check enforces complete name coverage, distinct boundary notes, section and family ownership, current mentions and linked examples. A review hash includes its parent role's digest and the reviewed row. For tested statements it also includes the complete boundary test source. After inspecting a changed decision, use `python3 scripts/check_family_review.py --show-key NAME` to obtain that row's new hash. Review judgments are maintained by hand.
