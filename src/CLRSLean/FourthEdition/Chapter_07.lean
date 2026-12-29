import CLRSLean.FourthEdition.Chapter_07.Section_07_1_Description_Of_Quicksort
import CLRSLean.FourthEdition.Chapter_07.Section_07_2_Performance_Of_Quicksort
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.Comparison_Probability
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.ExplicitRandomness.OperationalBridge
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.IndexedExpectation
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.Multiplicity
import CLRSLean.FourthEdition.Chapter_07.Section_07_4_Analysis_Of_Quicksort

/-!
# Chapter 7 — Quicksort

Native fourth-edition chapter guide.

## Current source

This guide sources fourth-edition §7.1–§7.4 from the native section modules
under {lit}`CLRSLean.FourthEdition.Chapter_07`.  Declarations retain the
{lit}`CLRS.Chapter07` namespace; the legacy import {lit}`CLRSLean.Chapter_07`
and its {lit}`Section_07_*` modules forward to these sources during the
compatibility period.

Chapter 7 covers functional and indexed array quicksort, including
deterministic and randomized comparison counts. The operational proof links
the finite random-priority model to the recursive comparison counter and
identifies its expectation with the closed form from the recurrence.

## Sections

* 7.1 Description of quicksort. The [indexed partition loop](CLRSLean/FourthEdition/Chapter_07/Section_07_1_Description_Of_Quicksort/IndexedPartition/) swaps keys
  in the inclusive array segment {lit}`[p, r]` and leaves the rest unchanged.
  It places the original rightmost key at index {lit}`q` after exactly
  {lit}`r - p` comparisons and {lit}`q - p + 1` swap calls, including
  self-swaps. The whole-array version and the stable list model satisfy
  the same pivot and region bounds. The main results include
  {lit}`CLRS.Chapter07.lomutoPartition_correct`,
  {lit}`CLRS.Chapter07.LomutoSpec.segment_perm`,
  {lit}`CLRS.Chapter07.lomutoPartition_whole_correct`,
  {lit}`CLRS.Chapter07.partitionAround_left_eq_filter`,
  {lit}`CLRS.Chapter07.partitionAround_right_eq_filter`,
  {lit}`CLRS.Chapter07.partitionAround_correct`,
  {lit}`CLRS.Chapter07.partitionAround_perm`,
  {lit}`CLRS.Chapter07.partitionLoop_invariant`,
  {lit}`CLRS.Chapter07.partitionLoop_correct`,
  {lit}`CLRS.Chapter07.clrsPartition_correct`,
  {lit}`CLRS.Chapter07.clrsPartitionArray_correct`,
  {lit}`CLRS.Chapter07.clrsPartitionArray_correct_with_trace`,
  {lit}`CLRS.Chapter07.partitionOnArray_pivot`,
  {lit}`CLRS.Chapter07.partitionOnArray_correct_with_pivot`,
  {lit}`CLRS.Chapter07.quickSort_perm`,
  {lit}`CLRS.Chapter07.quickSort_ordered`, and
  {lit}`CLRS.Chapter07.quickSort_correct`.

* 7.2 Performance of quicksort: {lit}`proved` for a deterministic
  comparison-count quadratic upper bound.  Main results:
  {lit}`CLRS.Chapter07.partitionAround_length_add`,
  {lit}`CLRS.Chapter07.quickSortComparisons_quadratic`.

* 7.3 Randomized quicksort. The [recursive array implementation](CLRSLean/FourthEdition/Chapter_07/Section_07_3_Randomized_Quicksort/IndexedQuicksort/)
  draws a pivot offset for each nontrivial subarray. For every schedule,
  {lit}`CLRS.Chapter07.Indexed.sort_correct` preserves the surrounding array
  and bounds the comparison and swap counts. Erasing the counters gives
  functional quicksort on the input segment by
  {lit}`CLRS.Chapter07.Indexed.sort_erase`. On equal keys, every schedule uses
  exactly {lit}`n(n-1)/2` comparisons. For distinct keys the
  [uniform expectation proof](CLRSLean/FourthEdition/Chapter_07/Section_07_3_Randomized_Quicksort/IndexedExpectation/)
  reindexes by the actual pivot rank. It gives the closed form on any valid
  segment by {lit}`CLRS.Chapter07.Indexed.program_mean_comparisons` and
  the whole-array bound {lit}`CLRS.Chapter07.Indexed.expectedCost_isBigTheta_nlogn`.
  For arbitrary multiplicities {lit}`CLRS.Chapter07.Indexed.program_mean_grouped`
  weights the two recursive costs by pivot frequency. The mean is invariant
  under segment permutation, including changes to exterior keys.

  The random-priority model also proves the expected-comparison closed
  form and {lit}`Θ(n log n)` asymptotic bound, including an explicit uniform
  sample space {lit}`Equiv.Perm (Fin n)`, its concrete permutation input to the
  executable first-pivot quicksort, an executable natural pair-trace counter,
  the pivot-symmetry theorem, and the exact expectation bridge.  Main results:
  {lit}`CLRS.Chapter07.harmonic_succ`,
  {lit}`CLRS.Chapter07.sum_mul_harmonic_eq`,
  {lit}`CLRS.Chapter07.sum_expectedComparisons_eq`,
  {lit}`CLRS.Chapter07.expectedComparisons_closed_form`,
  {lit}`CLRS.Chapter07.expectedComparisons_recurrence`,
  {lit}`CLRS.Chapter07.expectedComparisons_telescope`,
  {lit}`CLRS.Chapter07.expectedComparisons_clrs_harmonic_bound`,
  {lit}`CLRS.Chapter07.expectedComparisons_harmonic_bound`,
  {lit}`CLRS.Chapter07.expectedComparisons_quadratic`,
  {lit}`CLRS.Chapter07.expectedComparisons_monotone`,
  {lit}`CLRS.Chapter07.expectedComparisons_isBigTheta_nlogn`,
  {lit}`CLRS.Chapter07.expectedComparisons_succ_add_two`,
  {lit}`CLRS.Chapter07.sum_compared_prob_eq_expectedComparisons`,
  {lit}`CLRS.Chapter07.priorityPivot_uniform`,
  {lit}`CLRS.Chapter07.randomizedQuicksortOutput_correct`,
  {lit}`CLRS.Chapter07.randomizedQuicksortComparisonCount_eq_quickSortComparisons`,
  {lit}`CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_eq`,
  {lit}`CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_eq`, and
  {lit}`CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn`.

* 7.4 Analysis of quicksort: {lit}`proved` for the expected running time.
  The section identifies the expected running time with the expected number of
  comparisons `E[X]` (each comparison performs `O(1)` work and dominates all
  other operations), proves the indicator decomposition
  `E[X] = Σ_{i<j} P[z_i and z_j are compared] = Σ_{i<j} 2/(j-i+1)` through
  {lit}`CLRS.Chapter07.expectedRunningTime_eq_sum_compared_prob`, and closes
  with CLRS Theorem 7.1: the expected running time is `Θ(n log n)`
  ({lit}`CLRS.Chapter07.expectedRunningTime_isBigTheta_nlogn`), with the
  explicit harmonic upper bound
  {lit}`CLRS.Chapter07.expectedRunningTime_le_two_mul`.

## Current Gaps

* Allocation, random-number generation and RAM costs. The indexed execution
  counts key comparisons and swap calls, including self-swaps.
* Sharp {lit}`n log n` tail bound (Chernoff/Hoeffding) and lower bound
  ({lit}`Omega(n log n)` for comparison sorting).

The expected-comparison closed form, the {lit}`Θ(n log n)` asymptotic, the
pointwise bridge from the CLRS pair trace to recursive execution, and the
expectation bridge through pairwise indicators are proved.  Independence of
pair indicators is neither assumed nor needed: finite linearity of expectation
and the proved transposition symmetry suffice.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
