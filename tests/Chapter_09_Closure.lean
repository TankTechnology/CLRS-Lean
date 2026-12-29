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

-- The comparisons belong to the same result that certifies the extrema.
example : MinMaxCertificate [5,2,5] ⟨2,5,3⟩ ∧
    (⟨2,5,3⟩ : MinMaxResult).comparisons ≤ 3 := by
  have h : minMax? [5,2,5] = some ⟨2,5,3⟩ := by decide
  exact ⟨minMax?_correct h, minMax?_comparisons_le h⟩

example (r : MinMaxResult) (h : minMax? [8] = some r) : r.comparisons = 0 :=
  Nat.eq_zero_of_le_zero (minMax?_comparisons_le h)

-- Both zero-based ranks for a repeated maximum carry the same key.
private def repeatedMax := [1,9,9,3,4,2,5]

example : RankCertificate repeatedMax 5 9 ∧ RankCertificate repeatedMax 6 9 :=
  ⟨recursiveMedianOfMediansSelect?_correct (by native_decide),
   recursiveMedianOfMediansSelect?_correct (by native_decide)⟩

example : recursiveMedianOfMediansSelect? 7 repeatedMax = none := by native_decide
