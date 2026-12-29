import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Correctness
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Costs
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# CLRS Section 26.2 — Parallel Matrix Algorithms at Arbitrary Sizes

For a square matrix of side {lit}`n`, choose {lit}`k = ⌈log₂ n⌉` and extend
the matrix by zero to side {lit}`2^k`. A ring equivalence groups the scalar
entries into the nested quadrants used by the executable kernels. After the
kernel returns, flatten the quadrants and keep the leading {lit}`n × n`
square. For {lit}`n = 0` the kernel uses one zero scalar and the crop is empty.

Theorems {lit}`pMatMulPadded_correct` and {lit}`pAddPadded_correct` prove the
result over any ring. The work and span theorems measure the very same runs.
The scalar and fork/join model charges every padded leaf. Functional views,
index arithmetic, allocation, and physical data movement are uncharged.
-/

namespace CLRS
namespace Chapter27

universe u

/-- Flatten a depth-indexed block matrix by pairing each quadrant index with
the index within its block. This ring equivalence works over any ring. -/
def sqMatEquiv (R : Type u) [Ring R] : ∀ k : ℕ,
    Chapter04.SqMat R k ≃+* Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0 => (Matrix.uniqueRingEquiv (m := Fin 1) (A := R)).symm
  | k + 1 =>
      let indices : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
        finProdFinEquiv.trans (finCongr (pow_succ' (2 : ℕ) k).symm)
      ((sqMatEquiv R k).mapMatrix (m := Fin 2)).trans
        ((Matrix.compRingEquiv (Fin 2) (Fin (2 ^ k)) R).trans
          (Matrix.reindexRingEquiv R indices))

namespace MatrixPadding

variable {n m : ℕ} {R : Type u} [Ring R]

/-- Extend the matrix by zero outside the leading square. -/
def pad (_h : n ≤ m) (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Keep the leading square. -/
def crop (h : n ≤ m) (A : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  A.submatrix (Fin.castLE h) (Fin.castLE h)

@[simp] theorem pad_apply (h : n ≤ m) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    pad h A (Fin.castLE h i) (Fin.castLE h j) = A i j := by
  simp [pad, i.isLt, j.isLt]

theorem crop_add (h : n ≤ m) (A B : Matrix (Fin n) (Fin n) R) :
    crop h (pad h A + pad h B) = A + B := by
  ext i j
  simp [crop]

/-- Indices outside the image of the original matrix contribute zero
to each dot product. -/
theorem crop_mul (h : n ≤ m) (A B : Matrix (Fin n) (Fin n) R) :
    crop h (pad h A * pad h B) = A * B := by
  ext i j
  rw [crop, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    have hkn : ¬ k.val < n := fun hlt => hk ⟨⟨k.val, hlt⟩, rfl⟩
    simp [pad, hkn]
  · intro k
    simp

/-- Pad both inputs to the least power of two, run the supplied kernel,
and project its result. Zero extension and cropping are functional views.
The charged operations are precisely those of the padded kernel. -/
def run
    (kernel : ∀ k, Chapter04.SqMat R k → Chapter04.SqMat R k →
      Costed (Chapter04.SqMat R k))
    (A B : Matrix (Fin n) (Fin n) R) : Costed (Matrix (Fin n) (Fin n) R) :=
  let k := Nat.clog 2 n
  let h : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  let e := sqMatEquiv R k
  Costed.map (fun C => crop h (e C))
    (kernel k (e.symm (pad h A)) (e.symm (pad h B)))

end MatrixPadding

variable {n : ℕ} {R : Type u} [Ring R]

/-- Parallel addition of square matrices of arbitrary dimension. -/
def pAddPadded (A B : Matrix (Fin n) (Fin n) R) : Costed (Matrix (Fin n) (Fin n) R) :=
  MatrixPadding.run (pAdd R) A B

/-- Parallel multiplication of square matrices of arbitrary dimension. -/
def pMatMulPadded (A B : Matrix (Fin n) (Fin n) R) : Costed (Matrix (Fin n) (Fin n) R) :=
  MatrixPadding.run (pMatMul R) A B

/-! ## Correctness for arbitrary sizes -/

variable (A B : Matrix (Fin n) (Fin n) R)

/-- The crop preserves every original sum. -/
theorem pAddPadded_correct : (pAddPadded A B).value = A + B := by
  simp only [pAddPadded, MatrixPadding.run, Costed.map_value, pAdd_correct, map_add,
    RingEquiv.apply_symm_apply, MatrixPadding.crop_add]

/-- Even for odd dimensions, the padded parallel product is the original product. -/
theorem pMatMulPadded_correct : (pMatMulPadded A B).value = A * B := by
  simp only [pMatMulPadded, MatrixPadding.run, Costed.map_value, pMatMul_correct, map_mul,
    RingEquiv.apply_symm_apply, MatrixPadding.crop_mul]

/-! ## Exact costs and pointwise bounds -/

/-- The padded side length is strictly below twice the original positive size. -/
theorem MatrixPadding.side_lt (hn : 0 < n) : 2 ^ Nat.clog 2 n < 2 * n := by
  cases hk : Nat.clog 2 n with
  | zero =>
    simp
    omega
  | succ k =>
    have h : k < Nat.clog 2 n := by omega
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_of_lt_clog h) (by decide)

/-- The addition run counts the full padded square. -/
theorem pAddPadded_work_eq : (pAddPadded A B).work = pAddWork (2 ^ Nat.clog 2 n) := by
  simp only [pAddPadded, MatrixPadding.run, Costed.map_work, pAdd_work_eq]

/-- Exact critical path of the padded addition. -/
theorem pAddPadded_span_eq : (pAddPadded A B).span = 2 * Nat.clog 2 n + 1 := by
  simp only [pAddPadded, MatrixPadding.run, Costed.map_span, pAdd_span_eq, pAddSpan_pow_two]

/-- The multiplication run counts the full padded square. -/
theorem pMatMulPadded_work_eq :
    (pMatMulPadded A B).work = pMatMulExecWork (2 ^ Nat.clog 2 n) := by
  simp only [pMatMulPadded, MatrixPadding.run, Costed.map_work, pMatMul_work_eq]

/-- Exact critical path including the sequential P-ADD stage at each level. -/
theorem pMatMulPadded_span_eq :
    (pMatMulPadded A B).span = (Nat.clog 2 n) ^ 2 + 5 * Nat.clog 2 n + 1 := by
  simp only [pMatMulPadded, MatrixPadding.run, Costed.map_span, pMatMul_span_eq,
    pMatMulExecSpan_pow_two]

/-- Quadratic work in the original input dimension. -/
theorem pAddPadded_work_bounds (hn : 0 < n) :
    n ^ 2 ≤ (pAddPadded A B).work ∧ (pAddPadded A B).work ≤ 8 * n ^ 2 := by
  rw [pAddPadded_work_eq]
  have h := pAddWork_pow_two_bounds (Nat.clog 2 n)
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_mul'] at h
  exact ⟨(Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 2).trans h.1,
    h.2.trans (by nlinarith [Nat.pow_le_pow_left (MatrixPadding.side_lt hn).le 2])⟩

/-- Cubic work in the original input dimension. -/
theorem pMatMulPadded_work_bounds (hn : 0 < n) :
    n ^ 3 ≤ (pMatMulPadded A B).work ∧ (pMatMulPadded A B).work ≤ 32 * n ^ 3 := by
  rw [pMatMulPadded_work_eq]
  have h := pMatMulExecWork_pow_two_bounds (Nat.clog 2 n)
  rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, pow_mul'] at h
  exact ⟨(Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 3).trans h.1,
    h.2.trans (by nlinarith [Nat.pow_le_pow_left (MatrixPadding.side_lt hn).le 3])⟩


/-! ## Cost growth for arbitrary families of inputs -/

private theorem MatrixPadding.mono {cost : ℕ → ℕ} (h : Monotone cost) :
    Chapter04.MonotoneAbs (fun n => (cost (2 ^ Nat.clog 2 n) : ℝ)) :=
  Chapter04.monotoneAbs_natCast (fun _ _ hnm =>
    h (Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right _ hnm)))

variable (X Y : ∀ n : ℕ, Matrix (Fin n) (Fin n) R)

/-- The recorded work of padded P-ADD is quadratic for every input family. -/
theorem pAddPadded_work_bigTheta :
    Chapter03.isBigTheta (fun n => ((pAddPadded (X n) (Y n)).work : ℝ))
      (Chapter04.polynomialScale 2) := by
  simp_rw [pAddPadded_work_eq]
  refine Chapter03.isBigTheta_trans
    (Chapter04.allInput_bigTheta_of_criticalPowerScale 4 2 _ (by decide) (by decide)
      (MatrixPadding.mono pAddWork_monotone) ?_)
    (Chapter04.criticalPowerScale_isBigTheta_polynomialScale 2 2 (by decide))
  simpa [Nat.clog_pow 2 _ (by decide)] using pAddWork_exactPower_bigTheta

/-- The recorded span of padded P-ADD grows logarithmically. -/
theorem pAddPadded_span_bigTheta :
    Chapter03.isBigTheta (fun n => ((pAddPadded (X n) (Y n)).span : ℝ))
      (Chapter04.polynomialLogScale 2 0) := by
  simp_rw [pAddPadded, MatrixPadding.run, Costed.map_span, pAdd_span_eq]
  refine Chapter03.isBigTheta_trans
    (Chapter04.allInput_bigTheta_of_criticalPowerLogScale 1 2 _ (by decide) (by decide)
      (MatrixPadding.mono pAddSpan_monotone) ?_) ?_
  · simpa [Nat.clog_pow 2 _ (by decide)] using pAddSpan_exactPower_bigTheta
  · simpa using Chapter04.criticalPowerLogScale_isBigTheta_polynomialLogScale 2 0 (by decide)

/-- The recorded work of padded P-MATMUL is cubic for every input family. -/
theorem pMatMulPadded_work_bigTheta :
    Chapter03.isBigTheta (fun n => ((pMatMulPadded (X n) (Y n)).work : ℝ))
      (Chapter04.polynomialScale 3) := by
  simp_rw [pMatMulPadded_work_eq]
  refine Chapter03.isBigTheta_trans
    (Chapter04.allInput_bigTheta_of_criticalPowerScale 8 2 _ (by decide) (by decide)
      (MatrixPadding.mono pMatMulExecWork_monotone) ?_)
    (Chapter04.criticalPowerScale_isBigTheta_polynomialScale 2 3 (by decide))
  simpa [Nat.clog_pow 2 _ (by decide)] using pMatMulExecWork_exactPower_bigTheta

/-- The recorded span of padded P-MATMUL grows as the square of the logarithm. -/
theorem pMatMulPadded_span_bigTheta :
    Chapter03.isBigTheta (fun n => ((pMatMulPadded (X n) (Y n)).span : ℝ))
      (Chapter04.criticalPowerLogPolylogScale 1 2 1) := by
  simp_rw [pMatMulPadded, MatrixPadding.run, Costed.map_span, pMatMul_span_eq]
  refine Chapter04.allInput_bigTheta_of_powerStep 2 _ _ (by decide)
    (MatrixPadding.mono pMatMulExecSpan_monotone)
    (Chapter04.criticalPowerLogPolylogScale_monotoneAbs 1 2 1 (by decide))
    (Chapter04.criticalPowerLogPolylogScale_powerStepBound 1 2 1 (by decide) (by decide)) ?_
  simpa [Nat.clog_pow 2 _ (by decide),
    Chapter04.criticalPowerLogPolylogScale_exactPower 1 2 1 _ (by decide)] using
    pMatMulExecSpan_exactPower_bigTheta

end Chapter27
end CLRS
