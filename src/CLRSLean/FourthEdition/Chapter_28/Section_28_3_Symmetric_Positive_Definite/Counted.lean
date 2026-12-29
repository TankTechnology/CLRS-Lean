import CLRSLean.FourthEdition.Chapter_28.Section_28_3_Symmetric_Positive_Definite

/-!
# Counting Cholesky elimination

Charge each exact real operation once, sharing the pivot root and each entry
of the trailing matrix. A full trailing block has n² entries. Each update
uses a product, a division and a subtraction. Scaling the first column uses
another n divisions. The recurrence excludes storage and indexing. A singular
input is outside the correctness premise. This routine has no failure flag.
-/
namespace CLRS.Chapter28.Counted
open Matrix

structure Result (n : ℕ) where
  factor : Matrix (Fin n) (Fin n) ℝ
  roots : ℕ
  divisions : ℕ
  updates : ℕ

def Result.work {n : ℕ} (r : Result n) := r.roots + r.divisions + 2 * r.updates

noncomputable def run : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Result n
  | 0, _ => ⟨1, 0, 0, 0⟩
  | n+1, A =>
    let sub := run (choleskySchur A)
    ⟨choleskyFactor A sub.factor, sub.roots + 1, sub.divisions + n*n + n, sub.updates + n*n⟩

theorem work_step {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    (run A).work = (run (choleskySchur A)).work + 3*n^2 + n + 1 := by
  rw [run]
  simp only [Result.work]
  ring

theorem work_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (run A).work ≤ n^3 := by
  induction n with
  | zero => simp [run, Result.work]
  | succ n ih =>
    rw [work_step]
    nlinarith [ih (choleskySchur A)]

theorem run_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : IsSymPosDef A) :
    IsLowerTriangularPosDiag (run A).factor ∧ A = (run A).factor * (run A).factorᵀ ∧
    (run A).work ≤ n^3 := by
  suffices H : IsLowerTriangularPosDiag (run A).factor ∧ A = (run A).factor * (run A).factorᵀ from
    ⟨H.1, H.2, work_le A⟩
  induction n with
  | zero => exact ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨hl, he⟩ := ih _ (cholesky_schur_complement h)
    rw [run]
    exact choleskyFactor_spec A h _ hl he

end CLRS.Chapter28.Counted
