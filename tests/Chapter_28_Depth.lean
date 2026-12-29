import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_28

open Matrix CLRS.Chapter28

private def exchange2 := !![(0 : ℚ),1;1,0]
private def rowSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem unitIdentity : IsUnitLowerTriangular (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨by intro i j hij; simp [hij.ne], by simp⟩

example : -exchange2.det = 1 := by
  have h : rowSwap.permMatrix ℚ * exchange2 =
      (1 : Matrix (Fin 2) (Fin 2) ℚ) * 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rowSwap, Equiv.Perm.permMatrix, Equiv.swap_apply_def, exchange2,
        Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  simpa [rowSwap, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] using
    CLRS.Chapter28.det_eq_sign_mul_det_of_lup h unitIdentity

example (U : Matrix (Fin 2) (Fin 2) ℚ) :
    ((1 : Equiv.Perm (Fin 2)).permMatrix ℚ * U).det = U.det := by
  simp

private def sample := !![(2 : ℚ),1;3,4]
example : (eliminateWithCost sample (by decide)).value = !![(2 : ℚ),1;0,5/2] := by
  rw [CLRS.Chapter28.eliminateWithCost_value]
  native_decide

example : exchange2 0 0 = 0 ∧ (inverseWithCost exchange2).1 ≠ none := by
  refine ⟨rfl, ?_⟩
  rw [Ne, CLRS.Chapter28.inverseWithCost_eq_none_iff]
  norm_num [exchange2, Matrix.det_fin_two]

example : (inverseWithCost !![(2 : ℚ),1;2,1]).1 = none := by
  apply (CLRS.Chapter28.inverseWithCost_eq_none_iff _).mpr
  norm_num [Matrix.det_fin_two]

private noncomputable def spd := !![(4 : ℝ),2;2,5]
private noncomputable def lower := !![(2 : ℝ),0;1,2]

private theorem spdProof : IsSymPosDef spd := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro x hx
  have h : 0 < (2 * x 0 + x 1)^2 + 4 * (x 1)^2 := by
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, h1]
      rw [h1]
      nlinarith [sq_pos_of_ne_zero h0]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  simp [spd, dotProduct, mulVec, Fin.sum_univ_two]
  nlinarith

private theorem lowerFactor : lower * lower.transpose = spd := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [lower, spd, mul_apply, Fin.sum_univ_two]

example : ∃ L, IsLowerTriangularPosDiag L ∧ spd = L * L.transpose ∧ L = lower := by
  obtain ⟨L, hL, h⟩ := CLRS.Chapter28.cholesky_decomposition spd spdProof
  have hp : IsLowerTriangularPosDiag lower := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [lower] at *
    · intro i
      fin_cases i <;> norm_num [lower]
  exact ⟨L, hL, h, CLRS.Chapter28.cholesky_unique L lower hL hp (h.symm.trans lowerFactor.symm)⟩

example : (-lower) * (-lower).transpose = spd ∧ ¬ IsLowerTriangularPosDiag (-lower) := by
  refine ⟨by simp [lowerFactor], fun h => ?_⟩
  have h0 := h.2 0
  norm_num [lower] at h0

#assert_axioms CLRS.Chapter28.Counted.run_spec

example : (Counted.run spd).factor = lower ∧ (Counted.run spd).work = 6 := by
  obtain ⟨ht, he, _⟩ := Counted.run_spec spd spdProof
  have hl : IsLowerTriangularPosDiag lower := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [lower] at *
    · intro i
      fin_cases i <;> norm_num [lower]
  refine ⟨cholesky_unique _ _ ht hl (he.symm.trans lowerFactor.symm), ?_⟩
  simp [Counted.run, Counted.Result.work]

example (A : Matrix (Fin 0) (Fin 0) ℝ) : (Counted.run A).work = 0 := by
  simp [Counted.run, Counted.Result.work]

example : ¬ IsSymPosDef (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro h
  simpa using h.diag_pos 0
