import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_28

/-! # Chapter 28 flagship trust surface -/

#check CLRS.Chapter28.lupSolve_correct
#check CLRS.Chapter28.inv_eq_lup
#check CLRS.Chapter28.cholesky_decomposition
#check CLRS.Chapter28.lupDecomposeWithCost_correct
#check CLRS.Chapter28.lupDecomposeWithCost_eq_none_iff
#check CLRS.Chapter28.lupDecomposeWithCost_work_le
#check CLRS.Chapter28.permuteVector_eq_permMatrix_mulVec
#check CLRS.Chapter28.lupSolveWithCost_correct
#check CLRS.Chapter28.lupSolveWithCost_work_le

#assert_axioms CLRS.Chapter28.lupSolve_correct
#assert_axioms CLRS.Chapter28.inv_eq_lup
#assert_axioms CLRS.Chapter28.cholesky_decomposition
#assert_axioms CLRS.Chapter28.lupDecomposeWithCost_correct
#assert_axioms CLRS.Chapter28.lupDecomposeWithCost_eq_none_iff
#assert_axioms CLRS.Chapter28.lupDecomposeWithCost_work_le
#assert_axioms CLRS.Chapter28.permuteVector_eq_permMatrix_mulVec
#assert_axioms CLRS.Chapter28.lupSolveWithCost_correct
#assert_axioms CLRS.Chapter28.lupSolveWithCost_work_le

example : CLRS.Chapter28.substitutionCost 4 = 8 := by
  norm_num [CLRS.Chapter28.substitutionCost]

#assert_axioms CLRS.Chapter28.inverseWithCost_correct
#assert_axioms CLRS.Chapter28.inverseWithCost_success
#assert_axioms CLRS.Chapter28.inverseWithCost_work_le
#assert_axioms CLRS.Chapter28.inverseWithCost_failure
#assert_axioms CLRS.Chapter28.inverseWithCost_eq_none_iff

example {F : Type} [Field F] [DecidableEq F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (ha : A.det ≠ 0) :
    (CLRS.Chapter28.inverseWithCost A).1 = some A⁻¹ ∧
      (CLRS.Chapter28.inverseWithCost A).2 ≤ 6 * n ^ 3 :=
  CLRS.Chapter28.inverseWithCost_correct A ha

-- §28.1 Solving systems of linear equations
open CLRS.Chapter28 in
example {F : Type} [Field F] [DecidableEq F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    A.det ≠ 0 →
      ∃ factors,
        (lupDecomposeWithCost n A).result = some factors ∧
          IsUnitLowerTriangular factors.lower ∧
            IsUpperTriangular factors.upper ∧
              (∀ (i : Fin n), factors.upper i i ≠ 0) ∧
                Equiv.Perm.permMatrix F factors.perm * A = factors.lower * factors.upper ∧
                  (lupDecomposeWithCost n A).work ≤ 4 * n ^ 3 :=
  CLRS.Chapter28.lupDecomposeWithCost_correct A

open CLRS.Chapter28 in
example {F : Type} [Field F] [DecidableEq F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (lupDecomposeWithCost n A).result = none ↔ A.det = 0 :=
  CLRS.Chapter28.lupDecomposeWithCost_eq_none_iff A

-- §28.3 Symmetric positive-definite matrices and least-squares approximation
#assert_axioms CLRS.Chapter28.normal_equations_minimizes
open CLRS.Chapter28 in
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xh : Fin n → ℝ) :
    A.transpose.mulVec (A.mulVec xh - b) = 0 →
      ∀ (x : Fin n → ℝ), residualSq A b xh ≤ residualSq A b x :=
  CLRS.Chapter28.normal_equations_minimizes A b xh

-- §28.2
example :
    ∀ {F : Type} [Field F] {n : ℕ} [DecidableEq F] (A : Matrix (Fin n) (Fin n) F),
      (CLRS.Chapter28.inverseWithCost A).1 = Option.none ↔ A.det = 0 :=
  CLRS.Chapter28.inverseWithCost_eq_none_iff

-- §28.1
#assert_axioms CLRS.Chapter28.det_eq_sign_mul_det_of_lup
example :
    ∀ {F : Type} [Field F] {n : ℕ} {A L U : Matrix (Fin n) (Fin n) F} {σ : Equiv.Perm (Fin n)},
      Equiv.Perm.permMatrix F σ * A = L * U →
        CLRS.Chapter28.IsUnitLowerTriangular L → ↑↑(Equiv.Perm.sign σ) * A.det = U.det :=
  CLRS.Chapter28.det_eq_sign_mul_det_of_lup

-- §28.1
#assert_axioms CLRS.Chapter28.eliminateWithCost_value
example :
    ∀ {F : Type} [Field F] {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (h : B 0 0 ≠ 0),
      (CLRS.Chapter28.eliminateWithCost B h).value = CLRS.Chapter28.elimination B h * B :=
  CLRS.Chapter28.eliminateWithCost_value

-- §28.3
example :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      CLRS.Chapter28.IsSymPosDef A → ∃ L, CLRS.Chapter28.IsLowerTriangularPosDiag L ∧ A = L * L.transpose :=
  CLRS.Chapter28.cholesky_decomposition

-- §28.3
#assert_axioms CLRS.Chapter28.cholesky_unique
example :
    ∀ {n : ℕ} (L1 L2 : Matrix (Fin n) (Fin n) ℝ),
      CLRS.Chapter28.IsLowerTriangularPosDiag L1 →
        CLRS.Chapter28.IsLowerTriangularPosDiag L2 → L1 * L1.transpose = L2 * L2.transpose → L1 = L2 :=
  CLRS.Chapter28.cholesky_unique

-- §28.3
#assert_axioms CLRS.Chapter28.Counted.run_spec
example :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      CLRS.Chapter28.IsSymPosDef A →
        CLRS.Chapter28.IsLowerTriangularPosDiag (CLRS.Chapter28.Counted.run A).factor ∧
          A = (CLRS.Chapter28.Counted.run A).factor * (CLRS.Chapter28.Counted.run A).factor.transpose ∧
            (CLRS.Chapter28.Counted.run A).work ≤ n ^ 3 :=
  CLRS.Chapter28.Counted.run_spec
