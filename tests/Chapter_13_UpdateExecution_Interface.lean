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

-- The height theorem only needs the color and black-height invariants.
private def unordered : RBTree := node .black (node .red empty 8 empty) 4 empty

example : height empty ≤ 2 * Nat.log 2 (size empty + 1) :=
  height_log_bound _ (by simp [RedBlackShape, RootBlack, NoRedRed, BalancedBlackHeight])

example : ¬ BST unordered ∧ height unordered ≤ 2 * Nat.log 2 (size unordered + 1) := by
  refine ⟨by simp [unordered, BST, InTree], height_log_bound _ ?_⟩
  simp [unordered, RedBlackShape, RootBlack, NoRedRed, BalancedBlackHeight, blackHeight]

private theorem seven_valid : WellFormed seven := by
  simp [seven, leaf, WellFormed, RedBlackShape, RootBlack, NoRedRed,
    BalancedBlackHeight, blackHeight, BST, InTree]

-- A hit preserves all memberships. A descent to a new leaf adds 8 and
-- retains 2, while a different absent key stays absent.
example (q : Nat) : InTree q (insertCounted 2 seven).result ↔ InTree q seven := by
  rw [(insertCounted_correct 2 seven_valid).2.1]
  exact or_iff_right_of_imp (by rintro rfl; simp [seven, InTree])

example : WellFormed (insertCounted 8 seven).result ∧
    InTree 8 (insertCounted 8 seven).result ∧ InTree 2 (insertCounted 8 seven).result ∧
    ¬ InTree 9 (insertCounted 8 seven).result ∧ (insertCounted 8 seven).cost ≤ 14 := by
  obtain ⟨wf, mem, bound⟩ := insertCounted_correct 8 seven_valid
  refine ⟨wf, ?_, ?_, ?_, bound⟩ <;> rw [mem] <;> simp [seven, leaf, InTree]
