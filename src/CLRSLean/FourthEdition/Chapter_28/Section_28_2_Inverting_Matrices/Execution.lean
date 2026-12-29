import CLRSLean.FourthEdition.Chapter_28.Section_28_1_Linear_Equations.ExecutableLUP
import CLRSLean.FourthEdition.Chapter_28.Section_28_2_Inverting_Matrices

/-!
# Inversion by a shared LUP decomposition

Decompose once and store one costed solution for each column of the identity.
A failed pivot search skips all solves. The work model is the exact-algebra
model of Section 28.1. It counts pivot comparisons and field operations,
excluding indexing, copying and assembly of the output matrix. As in the
underlying functional solver, the accounting assumes reuse of intermediate
entries. It is independent of floating-point stability and compiler behavior.
-/

namespace CLRS.Chapter28
open Matrix

variable {F : Type} [Field F] {n : ℕ}

namespace Inversion

/-- The j-th right-hand side is the j-th column of the identity. -/
def solveColumns (f : LUPFactors n F) : Vector (VectorExecution n F) n :=
  Vector.ofFn fun j => lupSolveWithCost f.perm f.lower f.upper
    (fun i => (1 : Matrix (Fin n) (Fin n) F) i j)

def assemble (cols : Vector (VectorExecution n F) n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => cols[j.val].value i

def work (cols : Vector (VectorExecution n F) n) : ℕ :=
  ∑ j : Fin n, cols[j.val].work

theorem solveColumns_right {A : Matrix (Fin n) (Fin n) F} {f : LUPFactors n F}
    (hLUP : f.perm.permMatrix F * A = f.lower * f.upper)
    (hL : IsUnitLowerTriangular f.lower) (hU : IsUpperTriangular f.upper)
    (hd : ∀ i, f.upper i i ≠ 0) : A * assemble (solveColumns f) = 1 := by
  ext i j
  have hc := congrFun (lupSolveWithCost_correct hLUP hL hU hd
    (fun k => (1 : Matrix (Fin n) (Fin n) F) k j)) i
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, assemble, Matrix.of_apply,
    solveColumns, Vector.getElem_ofFn, Fin.eta] using hc

theorem solveColumns_work_le (f : LUPFactors n F) :
    work (solveColumns f) ≤ 2 * n ^ 3 := by
  calc
    _ ≤ ∑ _j : Fin n, 2 * n ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simp only [solveColumns, Vector.getElem_ofFn]
      exact lupSolveWithCost_work_le _ _ _ _
    _ = _ := by simp; ring

end Inversion
open Inversion
variable [DecidableEq F]

/-- The optional matrix and its charge come from the same factorization. -/
def inverseWithCost (A : Matrix (Fin n) (Fin n) F) :
    Option (Matrix (Fin n) (Fin n) F) × ℕ :=
  let d := lupDecomposeWithCost n A
  match d.result with
  | none => (none, d.work)
  | some f =>
    let cols := solveColumns f
    (some (assemble cols), d.work + work cols)

theorem inverseWithCost_eq_none_iff (A : Matrix (Fin n) (Fin n) F) :
    (inverseWithCost A).1 = none ↔ A.det = 0 := by
  rw [← lupDecomposeWithCost_eq_none_iff]
  unfold inverseWithCost
  cases h : (lupDecomposeWithCost n A).result <;> simp [h]

theorem inverseWithCost_failure (A : Matrix (Fin n) (Fin n) F) (h : A.det = 0) :
    inverseWithCost A = (none, (lupDecomposeWithCost n A).work) := by
  simp [inverseWithCost, (lupDecomposeWithCost_eq_none_iff A).mpr h]

theorem inverseWithCost_work_le (A : Matrix (Fin n) (Fin n) F) :
    (inverseWithCost A).2 ≤ 6 * n ^ 3 := by
  have hd := lupDecomposeWithCost_work_le A
  cases h : (lupDecomposeWithCost n A).result with
  | none => simp [inverseWithCost, h]; omega
  | some f =>
    have hs := solveColumns_work_le f
    simp only [inverseWithCost, h]
    omega

theorem inverseWithCost_success {A B : Matrix (Fin n) (Fin n) F}
    (h : (inverseWithCost A).1 = some B) :
    A * B = 1 ∧ B * A = 1 ∧ B = A⁻¹ := by
  have hr : A * B = 1 := by
    cases hd : (lupDecomposeWithCost n A).result with
    | none => simp [inverseWithCost, hd] at h
    | some f =>
      simp only [inverseWithCost, hd, Option.some.injEq] at h
      subst B
      obtain ⟨hl,hu,hf⟩ := lupDecomposeWithCost_sound A f hd
      exact solveColumns_right hf hl hu (lupDecomposeWithCost_upper_diag_ne_zero A f hd)
  exact ⟨hr, mul_eq_one_comm.mp hr, (Matrix.inv_eq_right_inv hr).symm⟩

theorem inverseWithCost_correct (A : Matrix (Fin n) (Fin n) F) (ha : A.det ≠ 0) :
    (inverseWithCost A).1 = some A⁻¹ ∧ (inverseWithCost A).2 ≤ 6 * n ^ 3 := by
  refine ⟨?_, inverseWithCost_work_le _⟩
  cases h : (inverseWithCost A).1 with
  | none => exact (ha ((inverseWithCost_eq_none_iff A).mp h)).elim
  | some b => rw [(inverseWithCost_success h).2.2]

end CLRS.Chapter28
