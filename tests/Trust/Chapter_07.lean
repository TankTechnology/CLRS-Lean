import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_07

/-! # Chapter 7 flagship trust surface -/

#check CLRS.Chapter07.partitionOnArray_correct
#check CLRS.Chapter07.partitionOnArray_pivot
#check CLRS.Chapter07.partitionOnArray_correct_with_pivot
#check CLRS.Chapter07.quickSort_correct
#check CLRS.Chapter07.sum_compared_prob_eq_expectedComparisons
#check CLRS.Chapter07.expectedRunningTime_isBigTheta_nlogn
#check CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_eq
#check CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn
#check CLRS.Chapter07.randomizedQuicksortComparisonCount_eq_quickSortComparisons
#check CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_eq
#check CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn

#assert_axioms CLRS.Chapter07.partitionOnArray_correct
#assert_axioms CLRS.Chapter07.partitionOnArray_pivot
#assert_axioms CLRS.Chapter07.partitionOnArray_correct_with_pivot
#assert_axioms CLRS.Chapter07.quickSort_correct
#assert_axioms CLRS.Chapter07.sum_compared_prob_eq_expectedComparisons
#assert_axioms CLRS.Chapter07.expectedRunningTime_isBigTheta_nlogn
#assert_axioms CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_eq
#assert_axioms CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn
#assert_axioms CLRS.Chapter07.randomizedQuicksortComparisonCount_eq_quickSortComparisons
#assert_axioms CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_eq
#assert_axioms CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn

example : CLRS.Chapter07.quickSort [5, 2, 4, 1, 3] = [1, 2, 3, 4, 5] := by
  decide

open CLRS.Chapter07

example (a : Array Nat) (h : a.toList ≠ []) :
    (partitionOnArray a).1[(partitionOnArray a).2]? = some (a.toList.getLast h) :=
  CLRS.Chapter07.partitionOnArray_pivot a h

example : partitionOnArray #[] = (#[], 0) := by decide

example : partitionOnArray #[3, 2] = (#[2, 3], 0) := by decide

example : PartitionOnArraySpec #[3, 2] (#[2, 3], 0) :=
  partitionOnArray_correct_with_pivot #[3, 2]

-- Index 1 also satisfies the two side bounds, but points to 3 instead of 2.
example : ¬ PartitionOnArraySpec #[3, 2] (#[2, 3], 1) := by
  intro h
  have hpivot := (h.2 (by decide)).2.1
  exact (by decide : (#[2, 3] : Array Nat)[1]? ≠ some 2) hpivot

example : partitionOnArray #[2, 3, 2] = (#[2, 2, 3], 1) := by decide
