import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_12

/-! # Chapter 12 flagship trust surface -/

#check CLRS.Chapter12.BSTree.insert_ordered
#check CLRS.Chapter12.BSTree.deleteViaTransplant_eq_delete
#check CLRS.Chapter12.BSTree.expected_depth_le_O_log
#check CLRS.Chapter12.BSTree.height_buildFromPerm_eq_treapHeight
#check CLRS.Chapter12.BSTree.expected_height_le_O_log

#assert_axioms CLRS.Chapter12.BSTree.insert_ordered
#assert_axioms CLRS.Chapter12.BSTree.deleteViaTransplant_eq_delete
#assert_axioms CLRS.Chapter12.BSTree.expected_depth_le_O_log
#assert_axioms CLRS.Chapter12.BSTree.height_buildFromPerm_eq_treapHeight
#assert_axioms CLRS.Chapter12.BSTree.expected_height_le_O_log

example :
    CLRS.Chapter12.BSTree.search 3
      (CLRS.Chapter12.BSTree.insert 3 CLRS.Chapter12.BSTree.empty) = true := by
  decide

open CLRS.Chapter12 CLRS.Chapter12.BSTree in
example (x : Nat) (t : BSTree) : deleteViaTransplant x t [] = delete x t :=
  CLRS.Chapter12.BSTree.deleteViaTransplant_eq_delete x t

-- §12.1 What is a binary search tree?
#assert_axioms CLRS.Chapter12.BSTree.search_eq_true_iff
open CLRS.Chapter12 in
example {x : ℕ} {t : BSTree} :
    t.Ordered →
      (BSTree.search x t = true ↔ BSTree.InTree x t) :=
  CLRS.Chapter12.BSTree.search_eq_true_iff

-- §12.2 Querying a binary search tree
#assert_axioms CLRS.Chapter12.BSTree.predecessor?_eq_some_iff
open CLRS.Chapter12 in
example {x p : ℕ} {t : BSTree} :
    t.Ordered →
      (BSTree.predecessor? x t = some p ↔
        BSTree.InTree p t ∧
          p < x ∧ ∀ (y : ℕ), BSTree.InTree y t → y < x → y ≤ p) :=
  CLRS.Chapter12.BSTree.predecessor?_eq_some_iff

#assert_axioms CLRS.Chapter12.BSTree.successor?_eq_some_iff
open CLRS.Chapter12 in
example {x s : ℕ} {t : BSTree} :
    t.Ordered →
      (BSTree.successor? x t = some s ↔
        BSTree.InTree s t ∧
          x < s ∧ ∀ (y : ℕ), BSTree.InTree y t → x < y → s ≤ y) :=
  CLRS.Chapter12.BSTree.successor?_eq_some_iff
