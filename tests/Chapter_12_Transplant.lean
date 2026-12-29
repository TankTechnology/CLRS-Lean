import CLRSLean.FourthEdition.Chapter_12

/-! # The successor lies below the immediate right child and has a right child. -/

open CLRS.Chapter12 CLRS.Chapter12.BSTree

private def tree : BSTree :=
  node (node empty 1 empty) 3 (node (node empty 5 (node empty 6 empty)) 7 empty)

example : search 4 tree = false := by decide
example : predecessor? 1 tree = none := by decide
example : successor? 7 tree = none := by decide
example : successor? 3 tree = some 5 := by decide
example : deleteViaTransplant 3 tree [] =
    node (node empty 1 empty) 5 (node (node empty 6 empty) 7 empty) := by native_decide
example : deleteViaTransplant 3 tree [] = delete 3 tree :=
  deleteViaTransplant_eq_delete _ _
example : deleteViaTransplant 4 tree [] = tree := by decide

private theorem tree_ordered : Ordered tree := by
  simp [tree, Ordered, AllLt, AllGt, InTree]

-- The missing key still has two neighboring keys. The successful queries
-- admit extremality certificates even when the queried key is absent.
example : ¬ InTree 4 tree ∧ InTree 6 tree := by
  rw [← search_eq_true_iff tree_ordered, ← search_eq_true_iff tree_ordered]
  decide

example : predecessor? 4 tree = some 3 ∧ successor? 4 tree = some 5 := by
  rw [predecessor?_eq_some_iff tree_ordered, successor?_eq_some_iff tree_ordered]
  simp [tree, InTree]

-- An inverted left child is present, but the search follows the right branch.
private def reversedChild : BSTree := node (node empty 6 empty) 3 empty
example : InTree 6 reversedChild ∧ search 6 reversedChild = false ∧ ¬ Ordered reversedChild := by
  refine ⟨?_, by decide, ?_⟩ <;> simp [reversedChild, InTree, Ordered, AllLt, AllGt]
