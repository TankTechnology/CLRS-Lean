import CLRSLean.FourthEdition.Chapter_28

/-! # Chapter 28 executable LUP concrete regressions -/

open Matrix
open CLRS.Chapter28

example :
    (lupDecomposeWithCost 2 (!![(0 : Rat), 1; 1, 0])).result.isSome := by
  native_decide

example :
    (lupDecomposeWithCost 2 (!![(0 : Rat), 0; 0, 0])).result = none := by
  native_decide

/-- The successful 2×2 run includes the one multiplier division performed
during the parent factor assembly. -/
example :
    (lupDecomposeWithCost 2 (!![(0 : Rat), 1; 1, 0])).work = 10 := by
  native_decide

-- A zero leading entry forces a pivot swap but does not imply singularity.
private def swapMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

example (b : Fin 2 → ℚ) :
    ∃ factors, (lupDecomposeWithCost 2 swapMatrix).result = some factors ∧
      (∀ i, factors.upper i i ≠ 0) ∧ factors.perm.permMatrix ℚ * swapMatrix =
        factors.lower * factors.upper ∧
      swapMatrix *ᵥ (lupSolveWithCost factors.perm factors.lower factors.upper b).value = b := by
  have hn : swapMatrix.det ≠ 0 := by norm_num [swapMatrix, Matrix.det_fin_two]
  obtain ⟨f, hr, hl, hu, hp, he, _⟩ := lupDecomposeWithCost_correct swapMatrix hn
  exact ⟨f, hr, hp, he, lupSolveWithCost_correct he hl hu hp b⟩

example : (lupDecomposeWithCost 2 swapMatrix).result ≠ none ∧
    (lupDecomposeWithCost 2 (0 : Matrix (Fin 2) (Fin 2) ℚ)).result = none := by
  rw [ne_eq, lupDecomposeWithCost_eq_none_iff, lupDecomposeWithCost_eq_none_iff]
  norm_num [swapMatrix, Matrix.det_fin_two]
