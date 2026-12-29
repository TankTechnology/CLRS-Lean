import CLRSLean.FourthEdition.Chapter_18

open CLRS.Chapter18 CLRS.Chapter18.BTree
namespace PageDepth

private def leaf (ks : List Nat) := node ks []
private def fork (xs ys : List Nat) := node [10] [leaf xs,leaf ys]
private def small := fork [2] [12]
private def full := leaf [1,2,3]

private theorem small_valid : WellFormed 2 small := by
  simp [small, fork, leaf, WellFormed, Sorted, ChildBounded, Occupancy]
  constructor
  · intro i hi
    interval_cases i <;> simp [keysOf]
  · exact .internal _ _ _ (by simp [heightOf]) (.leaf _) (by simp [SameDepth.leaf])

private theorem child_full_valid : WellFormed 2 (fork [1,2,3] [12]) := by
  simp [fork, leaf, WellFormed, Sorted, ChildBounded, Occupancy]
  constructor
  · intro i hi
    interval_cases i <;> simp [keysOf]
  · exact .internal _ _ _ (by simp [heightOf]) (.leaf _) (by simp [SameDepth.leaf])

private theorem loan_valid : WellFormed 2 (fork [2] [12,13]) := by
  simp [fork, leaf, WellFormed, Sorted, ChildBounded, Occupancy]
  constructor
  · intro i hi
    interval_cases i <;> simp [keysOf]
  · exact .internal _ _ _ (by simp [heightOf]) (.leaf _) (by simp [SameDepth.leaf])

private theorem full_valid : WellFormed 2 full := by
  simp [full, leaf, WellFormed, Sorted, ChildBounded, Occupancy]
  exact .leaf _

example : searchExec 2 small = true ∧ searchExec 10 small = true ∧
    searchExec 12 small = true ∧ searchExec 9 small ≠ true := by
  have h (x : Nat) := CLRS.Chapter18.BTree.searchExec_true_iff (x := x)
    small_valid.1 small_valid.2.1
  exact ⟨(h 2).mpr (by simp [mem, small, fork, leaf, keysOf]),
    (h 10).mpr (by simp [mem, small, fork, leaf, keysOf]),
    (h 12).mpr (by simp [mem, small, fork, leaf, keysOf]),
    fun found => (by simp [mem, small, fork, leaf, keysOf] : ¬ mem 9 small) ((h 9).mp found)⟩

-- A key in the wrong child is present yet unreachable by guided descent.
example : let bad := fork [12] [14]
    Sorted bad ∧ ¬ChildBounded bad ∧ mem 12 bad ∧ searchExec 12 bad = false := by
  have hs : Sorted (fork [12] [14]) := by simp [fork,leaf,Sorted]
  have hm : mem 12 (fork [12] [14]) := by simp [mem,fork,leaf,keysOf]
  have miss : searchExec 12 (fork [12] [14]) = false := by native_decide
  exact ⟨hs, fun h => Bool.false_ne_true (miss.symm.trans ((searchExec_true_iff hs h).mpr hm)), hm, miss⟩

example : small.heightOf ≤ 1 ∧ small.heightOf = 1 ∧ small.totalKeys = 3 ∧
    (node [] []).heightOf ≤ 0 := by
  have h := CLRS.Chapter18.BTree.wellFormed_height_log_bound 2 le_rfl small_valid
  have h0 := wellFormed_height_log_bound 2 le_rfl (wellFormed_empty 2 le_rfl)
  exact ⟨h.trans (by native_decide), by native_decide, by native_decide, h0.trans (by native_decide)⟩

-- A full child can split without increasing the height of its parent.
example : (insertRoot 2 4 full).heightOf = 1 ∧
    (insertRoot 2 4 (fork [1,2,3] [12])).heightOf = 1 := by
  rw [CLRS.Chapter18.BTree.insertRoot_height 2 4 le_rfl full_valid,
      insertRoot_height 2 4 le_rfl child_full_valid]
  native_decide

example : searchExec 4 (insertRoot 2 4 full) = true ∧
    searchExec 2 (insertRoot 2 4 full) = true ∧
    searchExec 5 (insertRoot 2 4 full) ≠ true ∧
    searchExec 2 (insertRoot 2 2 full) = true := by
  have h (x y : Nat) := CLRS.Chapter18.BTree.insertRoot_searchExec_true_iff 2 x y le_rfl full_valid
  simp only [Ne, h]
  simp [mem, full, leaf, keysOf]

-- Specialize the general two-case height theorem to a merge, a sibling
-- loan and a missing key, then determine the actual branch by evaluation.
example : (composedDeleteRoot 2 10 small).heightOf = 0 ∧
    (composedDeleteRoot 2 2 (fork [2] [12,13])).heightOf = 1 ∧
    (composedDeleteRoot 2 4 full).heightOf = 0 := by
  have hm := CLRS.Chapter18.BTree.composedDeleteRoot_height 2 10 le_rfl small_valid
  have hl := composedDeleteRoot_height 2 2 le_rfl loan_valid
  have hf := composedDeleteRoot_height 2 4 le_rfl full_valid
  have h1 : small.heightOf = 1 := by native_decide
  have h2 : (fork [2] [12,13]).heightOf = 1 := by native_decide
  have h3 : full.heightOf = 0 := by native_decide
  have m : (composedDeleteRoot 2 10 small).heightOf ≠ 1 := by native_decide
  have l : (composedDeleteRoot 2 2 (fork [2] [12,13])).heightOf ≠ 0 := by native_decide
  omega

end PageDepth
