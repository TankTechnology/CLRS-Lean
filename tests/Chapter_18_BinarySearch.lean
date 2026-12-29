import CLRSLean.FourthEdition.Chapter_18
import CLRSLean.Audit.Axioms

open CLRS.Chapter18 CLRS.Chapter18.BTree
#assert_axioms CLRS.Chapter18.BTree.BinarySearch.execute_correct
#assert_axioms CLRS.Chapter18.BTree.BinarySearch.probe_correct

open CLRS.Chapter18.BTree.BinarySearch

-- The strict upper boundary after two equal separators is index 3.
example : (probe 5 [2,5,5,7]).index = 3 ∧
    (probe 5 [2,5,5,7]).found = true ∧ (probe 5 [2,5,5,7]).comparisons ≤ 4 := by
  obtain ⟨idx, hit, cost⟩ := probe_correct (ks := [2,5,5,7]) (by decide) 5
  exact ⟨idx.trans (by decide), hit.mpr (by decide), cost.trans (by decide)⟩

private def sample : BTree := node [5] [node [2] [], node [7] []]
private theorem valid : WellFormed 2 sample := by
  simp [sample, WellFormed, Sorted, ChildBounded, Occupancy]
  constructor
  · intro i hi
    interval_cases i <;> simp [keysOf]
  · exact .internal _ _ _ (by simp [heightOf]) (.leaf _) (by simp [SameDepth.leaf])

example (x : Nat) : ((execute x sample).found = true ↔ x ∈ [5,2,7]) ∧
    (execute x sample).pages ≤ 2 ∧ (execute x sample).comparisons ≤ 6 := by
  obtain ⟨_, hit, _, pages, work⟩ := CLRS.Chapter18.BTree.BinarySearch.execute_correct
    le_rfl valid x
  have bound : (execute x sample).pages ≤ 2 := pages.trans (by native_decide)
  exact ⟨by simpa [mem, sample, keysOf] using hit, bound,
    work.trans ((Nat.mul_le_mul_right _ bound).trans (by native_decide))⟩

example : execute 5 sample = ⟨true,1,2⟩ ∧ execute 2 sample = ⟨true,2,3⟩ ∧
    execute 7 sample = ⟨true,2,4⟩ ∧ execute 1 sample = ⟨false,2,2⟩ ∧
    execute 8 sample = ⟨false,2,4⟩ ∧ execute 0 (node [] []) = ⟨false,1,0⟩ := by
  native_decide
