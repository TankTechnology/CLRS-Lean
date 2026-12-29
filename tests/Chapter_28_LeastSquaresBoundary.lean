import CLRSLean.FourthEdition.Chapter_28

open CLRS.Chapter28 Matrix

-- A rank-deficient zero matrix has two distinct solutions of the normal
-- equations. Both minimize the squared residual even without full column rank.
example (b : Fin 1 → ℝ) (x : Fin 1 → ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    (0 : Fin 1 → ℝ) ≠ 1 ∧ residualSq A b 0 ≤ residualSq A b x ∧
      residualSq A b 1 ≤ residualSq A b x := by
  exact ⟨zero_ne_one, normal_equations_minimizes 0 b 0 (by simp) x,
    normal_equations_minimizes 0 b 1 (by simp) x⟩
