import CLRSLean.FourthEdition.Chapter_26

open CLRS.Chapter27

private def tree : SpawnTree := .spawn (.leaf 7) (.spawn (.leaf 1) (.leaf 2))
example : tree.work = 12 ∧ tree.span = 8 := by decide
example : tree.span ≤ tree.work := SpawnTree.span_le_work tree
