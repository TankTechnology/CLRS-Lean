import CLRSLean.FourthEdition.Chapter_31.Section_31_2_Greatest_Common_Divisor.Execution

open CLRS.Chapter31

-- The lower bound applies to signed coefficients, including cancellations.
example (x y : ℤ) (h : 0 < x * 12 + y * 18) : 6 ≤ x * 12 + y * 18 := by
  have least := CLRS.Chapter31.gcd_is_smallest_positive_linear_combination 12 18 (by decide)
  exact least.2 ⟨h, x, y, rfl⟩

example : IsLeast {z : ℤ | 0 < z ∧ ∃ x y : ℤ, z = x * 0 + y * 18} 18 :=
  gcd_is_smallest_positive_linear_combination 0 18 (by decide)

example : ¬ ((0 : ℕ) ≠ 0 ∨ (0 : ℕ) ≠ 0) := by decide

-- The implementation recurses on the first argument.
example (a b : ℕ) : euclidWithCount a b = (a.gcd b, euclidDivisions b a) := by
  rw [euclidWithCount_spec, euclid_eq_gcd]

example : euclidWithCount 3 17 = (1, 3) ∧ euclidWithCount 17 3 = (1, 4) ∧
    (euclidWithCount 3 17).2 ≠ euclidDivisions 3 17 := by native_decide

example (b : ℕ) : euclidWithCount 0 b = (b, 0) := by rw [euclidWithCount]
