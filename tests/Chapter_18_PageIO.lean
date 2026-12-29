import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO

/-! # Executed B-tree page charges

Counters are ordinary reads, writes, and predecessor/successor reads.
-/

namespace CLRS.Chapter18.BTree.PageIO

private def leaf (xs : List Nat) : BTree := node xs []

private def fork (xs ys : List Nat) : BTree := node [10] [leaf xs, leaf ys]

-- Leaf insertion and a root split.
example : (insertRootIO 2 4 (leaf [1])).counts = ⟨2,1,0⟩ := by native_decide
example : (insertRootIO 2 4 (leaf [1,2,3])).counts = ⟨4,5,0⟩ := by native_decide

-- The median moves to the new root. Inserting it again adds one occurrence.
private theorem full_leaf : WellFormed 2 (leaf [1,2,3]) := by
  simp [leaf, WellFormed, Sorted, ChildBounded, Occupancy]
  exact SameDepth.leaf _

example : let r := insertRootIO 2 2 (leaf [1,2,3])
    WellFormed 2 r.tree ∧ (keysOf r.tree).count 2 = 2 ∧
      r.counts.total ≤ 5 * diskAccessBound 2 3 + 1 := by
  obtain ⟨perm, wf, cost⟩ := insertRootIO_correct 2 2 le_rfl full_leaf
  refine ⟨wf, ?_, ?_⟩
  · rw [perm.count_eq]
    simp [leaf, keysOf]
  · simpa [totalKeys, leaf, keysOf] using cost

-- Split a full child and descend on either side of its median.
example : (insertRootIO 2 1 (fork [2,3,4] [11])).counts = ⟨4,4,0⟩ := by native_decide
example : (insertRootIO 2 5 (fork [2,3,4] [11])).counts = ⟨4,4,0⟩ := by native_decide

-- Borrow from either side.
example : (deleteRootIO 2 11 (fork [1,2] [11])).counts = ⟨5,4,0⟩ := by native_decide
example : (deleteRootIO 2 1 (fork [1] [11,12])).counts = ⟨5,4,0⟩ := by native_decide
-- A merge contracts the root and writes the new root pointer.
example : (deleteRootIO 2 10 (fork [1] [11])).counts = ⟨5,4,0⟩ := by native_decide
example : (deleteRootIO 2 10 (fork [1] [11])).tree.keysOf = [1,11] := by native_decide
-- Each replacement walk visits its leaf once.
example : (deleteRootIO 2 10 (fork [1,2] [11])).counts = ⟨5,2,1⟩ := by native_decide
example : (deleteRootIO 2 10 (fork [1] [11,12])).counts = ⟨5,2,1⟩ := by native_decide

-- Repeated keys can force two nested predecessor walks in a tree of height two.
private def repeated : BTree :=
  node [1] [node [1,1] [leaf [1], leaf [1,1], leaf [1]],
            node [1] [leaf [1], leaf [1]]]

-- The example meets the structural assumptions of the multiset bound.
example : WellFormed 2 repeated := by
  simp [repeated, leaf, WellFormed, Sorted, ChildBounded, Occupancy]
  constructor
  · refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;> interval_cases i <;> simp [keysOf]
  · refine .internal _ _ _ ?_ (.internal _ _ _ ?_ (.leaf _) ?_) ?_
    · simp [heightOf]
    · simp [heightOf]
    · simp [SameDepth.leaf]
    · simp only [List.mem_singleton, forall_eq]
      exact .internal _ _ _ (by simp) (.leaf _) (by simp [SameDepth.leaf])

example : (deleteRootIO 2 1 repeated).counts.helperReads = 3 := by native_decide
example : (deleteRootIO 2 1 repeated).counts.helperReads > heightOf repeated := by native_decide
example : heightOf repeated = 2 := by native_decide

end CLRS.Chapter18.BTree.PageIO

#check CLRS.Chapter18.BTree.PageIO.insertRootIO_correct
#check CLRS.Chapter18.BTree.PageIO.deleteRootIO_correct

open CLRS.Chapter18.BTree in
example (x : Nat) {tr : CLRS.Chapter18.BTree} (h : WellFormedUnique 2 tr)
    (hx : x ∉ keyBag tr) : keyBag (PageIO.deleteRootIO 2 x tr).tree = keyBag tr := by
  rw [(PageIO.deleteRootIO_correct 2 x le_rfl h).1, Multiset.erase_of_notMem hx]
