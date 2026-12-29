import CLRSLean.FourthEdition.Chapter_07

open CLRS.Chapter07

example : let a := #[4, 1, 4, 2, 4]
          (partitionOnArray a).1[(partitionOnArray a).2]? = some 4 := by
  intro a
  exact partitionOnArray_pivot a (by decide)

-- Equal pivot keys stay in the left partition. Both sentinels are outside it.
example : let out := lomutoPartition #[7, 3, 5, 3, 9] 1 3
          out.array = #[7, 3, 3, 5, 9] ∧ out.comparisons = 2 := by
  exact ⟨by decide, (lomutoPartition_correct _ 1 3 (by decide) (by decide)).comparisons⟩

-- With the first key as pivot, balanced and skewed inputs pay different costs.
example : quickSortComparisons [2, 1, 3] = 2 ∧ quickSortComparisons [1, 2, 3] = 3 := by
  decide

example (a : Array Nat) (hd : a.toList.Nodup) :
    Indexed.expectedCost a ≤ 2 * (a.size : ℝ) * (CLRS.Chapter07.harmonic a.size : ℝ) := by
  rw [Indexed.expectedCost_eq hd]
  exact expectedRunningTime_le_two_mul _
