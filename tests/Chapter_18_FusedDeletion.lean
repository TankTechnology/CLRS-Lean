import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.FusedBounds
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO

/-! # Repeated separators, extreme extraction, borrowing and root shrinkage -/
namespace CLRS.Chapter18.BTree.PageIO

-- Independently of the chosen sibling, both trees remain legal and their
-- bags agree. The single descent has a logarithmic bound even with duplicates.
example (t x : Nat) (ht : 2 ≤ t) {tr : BTree} (hw : WellFormed t tr) :
    let a := deleteFused t x tr
    let b := deleteRootIO t x tr
    WellFormed t a.tree ∧ WellFormed t b.tree ∧ keyBag a.tree = keyBag b.tree ∧
      a.counts.total ≤ 6 * Nat.log t ((totalKeys tr + 1) / 2) + 4 := by
  obtain ⟨bag,wf,bound⟩ := deleteFused_correct t x ht hw
  dsimp only
  rw [deleteRootIO_eq t x ht hw, composedDeleteRoot_keyBag t x ht hw]
  exact ⟨wf, composedDeleteRoot_wellFormed t x ht hw, bag, bound.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (wellFormed_height_log_bound t ht hw)) _)⟩

private def leaf (xs : List Nat) : BTree := node xs []

private def two (l r : List Nat) : BTree := node [10] [leaf l, leaf r]

private def duplicates : BTree :=
  node [1] [node [1,1] [leaf [1], leaf [1,1], leaf [1]],
            node [1] [leaf [1], leaf [1]]]

private theorem valid : WellFormed 2 duplicates := by
  simp [duplicates, leaf, WellFormed, Sorted, ChildBounded, Occupancy]
  constructor
  · refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;> interval_cases i <;> simp [keysOf]
  · refine .internal _ _ _ ?_ (.internal _ _ _ ?_ (.leaf _) ?_) ?_
    · simp [heightOf]
    · simp [heightOf]
    · simp [SameDepth.leaf]
    · simp only [List.mem_singleton, forall_eq]
      exact .internal _ _ _ (by simp) (.leaf _) (by simp [SameDepth.leaf])

-- Three helper reads in the two-walk implementation, none in the fused run.
example : (deleteRootIO 2 1 duplicates).counts.helperReads = 3 := by native_decide
example : (deleteFused 2 1 duplicates).counts = ⟨8,5,0⟩ := by native_decide
example : (deleteFused 2 1 duplicates).tree.keysOf = List.replicate 9 1 := by native_decide
example : (deleteFused 2 1 duplicates).tree.WellFormed 2 ∧
    (deleteFused 2 1 duplicates).tree.keyBag = (deleteRootIO 2 1 duplicates).tree.keyBag := by
  obtain ⟨bag,wf,_⟩ := deleteFused_correct 2 1 (by decide) valid
  exact ⟨wf, bag.trans (by rw [deleteRootIO_eq 2 1 (by decide) valid,
    composedDeleteRoot_keyBag 2 1 (by decide) valid])⟩

-- A predecessor and a successor are extracted in the recursive call.
example : (deleteFused 2 10 (two [2,7] [13])).tree.keysOf = [7,2,13] := by native_decide
example : (deleteFused 2 10 (two [2] [13,14])).tree.keysOf = [13,2,14] := by native_decide
example : (deleteFused 2 10 (two [2] [13,14])).counts = ⟨5,2,0⟩ := by native_decide

-- Rotate on either side, then exercise a merge followed by root contraction.
example : (deleteFused 2 2 (two [2] [13,14])).tree.keysOf = [13,10,14] := by native_decide
example : (deleteFused 2 13 (two [2,7] [13])).tree.keysOf = [7,2,10] := by native_decide
example : (deleteFused 2 10 (two [2] [13])).tree.keysOf = [2,13] := by native_decide
example : (deleteFused 2 10 (two [2] [13])).counts = ⟨5,4,0⟩ := by native_decide
example : (deleteFused 2 0 (two [2] [13])).tree.keysOf = [2,10,13] := by native_decide
example : (deleteFused 2 0 (leaf [])).counts = ⟨2,1,0⟩ := by native_decide

-- The middle child is minimal. The old algorithm borrows from the right
-- while fused deletion merges with the left. Equal bags permit both shapes.
private def asymmetric : BTree := node [5,10] [leaf [1], leaf [8], leaf [13,15]]

example : (deleteRootIO 2 8 asymmetric).tree.keysOf = [5,13,1,10,15] := by native_decide
example : (deleteFused 2 8 asymmetric).tree.keysOf = [10,1,5,13,15] := by native_decide

end CLRS.Chapter18.BTree.PageIO
