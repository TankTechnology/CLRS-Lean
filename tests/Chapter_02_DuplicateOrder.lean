import CLRSLean.FourthEdition.Chapter_02

open CLRS.Chapter02

-- The order condition alone would allow dropping one of the equal keys.
example : let xs := [2, 0, 2, 1]
          Ordered (insertionSort xs) ∧ (insertionSort xs).Perm xs :=
  ⟨insertionSort_sorted _, insertionSort_perm _⟩

-- Dropping a copy can preserve order while changing multiplicity.
example : Ordered [0, 1, 2] ∧ ¬ ([0, 1, 2] : List Nat).Perm [2, 0, 2, 1] := by
  constructor
  · simp [Ordered]
  · intro h
    have hlen := h.length_eq
    simp at hlen
