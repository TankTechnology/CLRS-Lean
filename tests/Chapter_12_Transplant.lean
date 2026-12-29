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
