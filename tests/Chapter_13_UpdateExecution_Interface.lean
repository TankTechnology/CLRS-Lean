import CLRSLean.FourthEdition.Chapter_13

/-! Functional red-black updates with recorded descent, join and repair. -/

open CLRS.Chapter13 CLRS.Chapter13.RBTree

private def leaf (x : Nat) := node .black empty x empty
private def seven := node .black (node .black (leaf 1) 2 (leaf 3)) 4
  (node .black (leaf 5) 6 (leaf 7))

-- The successor sits below the right child. Both deficit directions occur.
example : (deleteCounted 4 seven).steps =
    [.repaint, .hit, .join, .baldR, .minimum, .baldL, .minimum] := by decide

example : keys (deleteCounted 4 seven).result = [1, 2, 3, 5, 6, 7] := by decide

-- A missing key terminates at a leaf without invoking join.
example : (deleteCounted 8 seven).steps =
    [.repaint, .right, .baldR, .right, .baldR, .right, .baldR, .stop] := by decide

-- A red successor subtree is rebuilt directly.
example : (deleteCounted 2 (node .black (node .red empty 1 empty) 2
    (node .red empty 3 empty))).steps =
    [.repaint, .hit, .join, .rebuild, .minimum] := by decide

example : (insertCounted 2 seven).steps = [.repaint, .left, .balanceLeft, .hit] := by decide
example : (insertCounted 8 seven).cost = 8 := by decide
example : (deleteCounted 1 empty).steps = [.repaint, .stop] := by decide

example (x : Nat) (t : RBTree) (h : WellFormed t) :
    WellFormed (deleteCounted x t).result ∧
    (deleteCounted x t).cost ≤ 4 * Nat.log 2 (size t + 1) + 2 :=
  ⟨(deleteCounted_correct x h).1, (deleteCounted_correct x h).2.2⟩
