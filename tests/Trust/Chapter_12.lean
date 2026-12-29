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

-- §12.1
#assert_axioms CLRS.Chapter12.BSTree.RepresentsW.tree_unique
example :
    ∀ {s : CLRS.Chapter12.BSTree.Store} {p : Option ℕ} {t1 : CLRS.Chapter12.BSTree} {S1 : Finset ℕ}
      {t2 : CLRS.Chapter12.BSTree} {S2 : Finset ℕ},
      CLRS.Chapter12.BSTree.RepresentsW s p t1 S1 → CLRS.Chapter12.BSTree.RepresentsW s p t2 S2 → t1 = t2 :=
  CLRS.Chapter12.BSTree.RepresentsW.tree_unique

-- §12.1
#assert_axioms CLRS.Chapter12.BSTree.expected_depth_le_two_harmonic
example :
    ∀ {n : ℕ} (j : Fin n),
      (CLRS.Probability.fintypeExpect fun π : Equiv.Perm (Fin n) =>
          ↑(CLRS.Chapter12.BSTree.depth (↑j) (CLRS.Chapter12.BSTree.buildFromPerm π))) ≤
        2 * ↑(harmonic n) :=
  CLRS.Chapter12.BSTree.expected_depth_le_two_harmonic

-- §12.2
#assert_axioms CLRS.Chapter12.BSTree.predecessorZipper_eq_predecessor?
example :
    ∀ (x : ℕ) (t : CLRS.Chapter12.BSTree),
      t.Ordered →
        CLRS.Chapter12.BSTree.InTree x t →
          CLRS.Chapter12.BSTree.predecessorZipper x t = CLRS.Chapter12.BSTree.predecessor? x t :=
  CLRS.Chapter12.BSTree.predecessorZipper_eq_predecessor?

-- §12.2
#assert_axioms CLRS.Chapter12.BSTree.searchCost_le_height
example :
    ∀ (x : ℕ) (t : CLRS.Chapter12.BSTree), CLRS.Chapter12.BSTree.searchCost x t ≤ t.height + 1 :=
  CLRS.Chapter12.BSTree.searchCost_le_height

-- §12.3
example :
    ∀ (n : ℕ), CLRS.Chapter12.BSTree.expectedHeight n ≤ 30 * (1 + Real.log ↑n) :=
  CLRS.Chapter12.BSTree.expected_height_le_O_log

-- §12.3
#assert_axioms CLRS.Chapter12.BSTree.search_delete_eq_true_iff
example :
    ∀ {x y : ℕ} {t : CLRS.Chapter12.BSTree},
      t.Ordered →
        (CLRS.Chapter12.BSTree.search y (CLRS.Chapter12.BSTree.delete x t) = Bool.true ↔
          CLRS.Chapter12.BSTree.search y t = Bool.true ∧ y ≠ x) :=
  CLRS.Chapter12.BSTree.search_delete_eq_true_iff

-- §12.3
#assert_axioms CLRS.Chapter12.BSTree.ParentDeletion.execute_correct
example :
    ∀ {t : CLRS.Chapter12.BSTree} {F : Finset ℕ} {h : CLRS.Chapter12.BSTree.ParentDeletion.Handle},
      CLRS.Chapter12.BSTree.ParentDeletion.Represents h t F →
        t.Ordered →
          ∀ (x : ℕ),
            (CLRS.Chapter12.BSTree.delete x t).Ordered ∧
              CLRS.Chapter12.BSTree.ParentDeletion.Frame h.store
                  (CLRS.Chapter12.BSTree.ParentDeletion.execute x h).store F ∧
                ∃ G ⊆ F,
                  CLRS.Chapter12.BSTree.ParentDeletion.Represents
                    (CLRS.Chapter12.BSTree.ParentDeletion.execute x h) (CLRS.Chapter12.BSTree.delete x t) G :=
  CLRS.Chapter12.BSTree.ParentDeletion.execute_correct
