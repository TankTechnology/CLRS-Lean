import CLRSLean.FourthEdition.Chapter_14

open CLRS.Chapter15

example (xs ys : List Nat) :
    IsCommonSubsequence xs ys (LCSTraceback.execute xs ys).seq ∧
    (LCSTraceback.execute xs ys).moves ≤ xs.length + ys.length := by
  have h := LCSTraceback.execute_correct xs ys
  exact ⟨h.1, (Nat.le_add_right _ _).trans h.2.2.2.2⟩

example : LCSTraceback.execute ([] : List Nat) [] = ⟨[], 1, 0⟩ := by decide
example : LCSTraceback.execute [1, 2] [] = ⟨[], 3, 0⟩ := by decide
example : LCSTraceback.execute [] [1, 2, 3] = ⟨[], 4, 0⟩ := by decide
example : LCSTraceback.execute [1, 2] [3, 4] = ⟨[], 9, 2⟩ := by decide

-- Both singleton solutions are optimal. The first mismatch drops the left head.
example : LCSTraceback.execute [1, 2] [2, 1] = ⟨[2], 9, 2⟩ := by decide
example : LCSTraceback.execute [1, 1, 2] [1, 2] = ⟨[1, 2], 12, 3⟩ := by decide
example : LCSTraceback.execute [1, 2] [0, 1, 2] = ⟨[1, 2], 12, 3⟩ := by decide
example : LCSTraceback.execute ['A', 'B', 'A'] ['A', 'B', 'A'] =
    ⟨['A', 'B', 'A'], 16, 3⟩ := by decide
