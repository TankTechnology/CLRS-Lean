import CLRSLean.Chapter_09

#check CLRS.Chapter09.minMax?_correct
#check CLRS.Chapter09.minMax?_comparisons_le
#check CLRS.Chapter09.quickSelect?_correct
#check CLRS.Chapter09.freshRandomizedSelectWithRanks?_correct
#check CLRS.Chapter09.freshRandomizedSelectContinuationSize_le_subproblemSize
#check CLRS.Chapter09.freshRandomizedSelectExpectedComparisons_linear_bound
#check CLRS.Chapter09.recursiveMedianOfMediansSelect?_correct
#check CLRS.Chapter09.recursiveMedianOfMediansComparisonCost_linear_bound

#print axioms CLRS.Chapter09.minMax?_correct
#print axioms CLRS.Chapter09.minMax?_comparisons_le
#print axioms CLRS.Chapter09.quickSelect?_correct
#print axioms CLRS.Chapter09.freshRandomizedSelectWithRanks?_correct
#print axioms CLRS.Chapter09.freshRandomizedSelectContinuationSize_le_subproblemSize
#print axioms CLRS.Chapter09.freshRandomizedSelectExpectedComparisons_linear_bound
#print axioms CLRS.Chapter09.recursiveMedianOfMediansSelect?_correct
#print axioms CLRS.Chapter09.recursiveMedianOfMediansComparisonCost_linear_bound

open CLRS.Chapter09

example : minMax? [] = none := rfl
example : minMax? [8] = some ⟨8, 8, 0⟩ := rfl
example : minMax? [5, 2, 5] = some ⟨2, 5, 3⟩ := by decide

-- A residual group of two remains after the first full group.
example (k : Nat) :
    recursiveMedianOfMediansComparisonCost k [1, 9, 9, 3, 4, 2, 5] ≤ 700 :=
  recursiveMedianOfMediansComparisonCost_linear_bound k _
