import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_18

/-! # Chapter 18 flagship trust surface -/

#check CLRS.Chapter18.BTree.insertRoot_correct
#check CLRS.Chapter18.BTree.composedDeleteRoot_correct
#check CLRS.Chapter18.BTree.diskAccessBound_isBigO_log_t

#assert_axioms CLRS.Chapter18.BTree.insertRoot_correct
#assert_axioms CLRS.Chapter18.BTree.composedDeleteRoot_correct
#assert_axioms CLRS.Chapter18.BTree.diskAccessBound_isBigO_log_t

example : CLRS.Chapter18.BTree.searchExec 10 (.node [10] []) = true := by
  rw [CLRS.Chapter18.BTree.searchExec.eq_def]
  norm_num

#check CLRS.Chapter18.BTree.PageIO.insertRootIO_spec
#assert_axioms CLRS.Chapter18.BTree.PageIO.insertRootIO_spec
#check CLRS.Chapter18.BTree.PageIO.insertRootIO_correct
#assert_axioms CLRS.Chapter18.BTree.PageIO.insertRootIO_correct
#check CLRS.Chapter18.BTree.PageIO.insertRootIO_le_height
#assert_axioms CLRS.Chapter18.BTree.PageIO.insertRootIO_le_height
#check CLRS.Chapter18.BTree.PageIO.deleteRootIO_eq
#assert_axioms CLRS.Chapter18.BTree.PageIO.deleteRootIO_eq
#check CLRS.Chapter18.BTree.PageIO.deleteRootIO_counts
#assert_axioms CLRS.Chapter18.BTree.PageIO.deleteRootIO_counts
#check CLRS.Chapter18.BTree.PageIO.deleteRootIO_le_height
#assert_axioms CLRS.Chapter18.BTree.PageIO.deleteRootIO_le_height
#check CLRS.Chapter18.BTree.PageIO.deleteRootIO_le_height_multiset
#assert_axioms CLRS.Chapter18.BTree.PageIO.deleteRootIO_le_height_multiset
#check CLRS.Chapter18.BTree.PageIO.deleteRootIO_correct
#assert_axioms CLRS.Chapter18.BTree.PageIO.deleteRootIO_correct

open CLRS.Chapter18.BTree in
example (t x : Nat) (ht : 2 ≤ t) {tr : CLRS.Chapter18.BTree}
    (hwf : WellFormedUnique t tr) :
    let r := PageIO.deleteRootIO t x tr
    keyBag r.tree = (keyBag tr).erase x ∧ WellFormedUnique t r.tree ∧
    r.counts.total ≤ 8 * diskAccessBound t (totalKeys tr) :=
  CLRS.Chapter18.BTree.PageIO.deleteRootIO_correct t x ht hwf

#assert_axioms CLRS.Chapter18.BTree.PageIO.deleteFused_correct

open CLRS.Chapter18.BTree in
example (t x : Nat) (ht : 2 ≤ t) {tr : CLRS.Chapter18.BTree} (hw : WellFormed t tr) :
    let z := PageIO.deleteFused t x tr
    keyBag z.tree = (keyBag tr).erase x ∧ WellFormed t z.tree ∧
    z.counts.total ≤ 6 * heightOf tr + 4 :=
  CLRS.Chapter18.BTree.PageIO.deleteFused_correct t x ht hw

-- §18.2 Basic operations on B-trees
open CLRS.Chapter18 in
example (t x : ℕ) :
    2 ≤ t →
      ∀ {tr : BTree},
        BTree.WellFormed t tr →
          let r := BTree.PageIO.insertRootIO t x tr
          r.tree.keysOf.Perm (tr.keysOf ++ [x]) ∧
            BTree.WellFormed t r.tree ∧
              r.counts.total ≤ 5 * BTree.diskAccessBound t tr.totalKeys + 1 :=
  CLRS.Chapter18.BTree.PageIO.insertRootIO_correct t x
