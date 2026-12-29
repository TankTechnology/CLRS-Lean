import CLRSLean.FourthEdition.Chapter_04.MatrixExecution

/-!
# Charged products for arbitrary square sizes

Packing a flat matrix into the block representation is a ring equivalence
at every dyadic side. For other positive sizes, extend the matrix by zeros,
multiply and keep the original corner. The empty input bypasses both
packing and arithmetic. A distinct counter records entries copied if the
two packed inputs and cropped output are materialized.
-/

namespace CLRS.Chapter04.MatrixExecution

variable {n : Nat} {R : Type u} [Ring R]

/-- Identify a recursive block matrix with its flat representation. -/
def flatten (R : Type u) [Ring R] :
    (k : Nat) → SqMat R k ≃+* Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0 => (Matrix.uniqueRingEquiv (m := Fin 1) (A := R)).symm
  | k+1 =>
    let e := finProdFinEquiv.trans (finCongr (pow_succ' 2 k).symm)
    ((flatten R k).mapMatrix (m := Fin 2)).trans
      ((Matrix.compRingEquiv _ _ R).trans (Matrix.reindexRingEquiv R e))

abbrev paddedSize (n : Nat) : Nat := 2 ^ Nat.clog 2 n

theorem paddedSize_least (n k : Nat) (h : n ≤ 2 ^ k) : paddedSize n ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow h)

theorem paddedSize_bounds (hn : 0 < n) : n ≤ paddedSize n ∧ paddedSize n < 2 * n := by
  refine ⟨Nat.le_pow_clog (by decide) n, ?_⟩
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst n
    simp [paddedSize]
  · have hk := Nat.clog_pos (by decide : 1 < 2) h
    have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    convert Nat.mul_lt_mul_of_pos_left hl (by decide : 0 < 2) using 1
    rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hk]

def embed (n : Nat) : Fin n → Fin (paddedSize n) :=
  Fin.castLE (Nat.le_pow_clog (by decide) n)

def extend (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (paddedSize n)) (Fin (paddedSize n)) R :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
    else 0

def pad (A : Matrix (Fin n) (Fin n) R) : SqMat R (Nat.clog 2 n) :=
  (flatten R _).symm (extend A)

def crop (n : Nat) (X : SqMat R (Nat.clog 2 n)) : Matrix (Fin n) (Fin n) R :=
  (flatten R _ X).submatrix (embed n) (embed n)

@[simp] theorem extend_embed (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    extend A (embed n i) (embed n j) = A i j := by
  simp [extend, embed]

theorem crop_pad (A : Matrix (Fin n) (Fin n) R) : crop n (pad A) = A := by
  ext i j
  simp [crop, pad]

theorem crop_mul_pad (A B : Matrix (Fin n) (Fin n) R) :
    crop n (pad A * pad B) = A * B := by
  ext i j
  rw [crop, map_mul, pad, pad, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  have he : Function.Injective (embed n) := Fin.castLE_injective _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (embed n))) ?_,
    Finset.sum_image he.injOn]
  · simp only [extend_embed]
  · intro k _ hk
    have ho : ¬ k.val < n := by
      intro h
      exact hk (Finset.mem_image.mpr ⟨⟨k.val,h⟩, Finset.mem_univ _, rfl⟩)
    simp [extend, ho]

structure FlatResult (R : Type u) (n : Nat) where
  value : Matrix (Fin n) (Fin n) R
  work : Nat
  copies : Nat

/-- The two inputs have padded side, while the cropped output has side n. -/
def paddedRun (alg : ∀ k, SqMat R k → SqMat R k → Result R k)
    (A B : Matrix (Fin n) (Fin n) R) : FlatResult R n :=
  if n = 0 then ⟨0,0,0⟩ else
    let r := alg _ (pad A) (pad B)
    ⟨crop n r.value, r.work, 2 * paddedSize n ^ 2 + n ^ 2⟩

theorem padded_mul_correct (A B : Matrix (Fin n) (Fin n) R) :
    (paddedRun (mulWithCost R) A B).value = A * B := by
  rw [paddedRun]
  split
  · subst n
    ext i
    exact Fin.elim0 i
  · exact (congrArg (crop n) (mulWithCost_correct _ _ _ _).1).trans (crop_mul_pad A B)

theorem padded_strassen_correct (A B : Matrix (Fin n) (Fin n) R) :
    (paddedRun (strassenWithCost R) A B).value = A * B := by
  rw [paddedRun]
  split
  · subst n
    ext i
    exact Fin.elim0 i
  · exact (congrArg (crop n) (strassenWithCost_correct _ _ _ _).1).trans (crop_mul_pad A B)

theorem padded_copies_le (alg : ∀ k, SqMat R k → SqMat R k → Result R k)
    (A B : Matrix (Fin n) (Fin n) R) : (paddedRun alg A B).copies ≤ 9 * n ^ 2 := by
  simp only [paddedRun]
  split
  · exact Nat.zero_le _
  · rename_i h
    have := Nat.pow_le_pow_left (paddedSize_bounds (Nat.pos_of_ne_zero h)).2.le 2
    dsimp only
    nlinarith

theorem padded_mul_bounds (A B : Matrix (Fin n) (Fin n) R) :
    n ^ 3 ≤ (paddedRun (mulWithCost R) A B).work ∧
    (paddedRun (mulWithCost R) A B).work ≤ 16 * n ^ 3 := by
  by_cases h : n = 0
  · simp [paddedRun, h]
  simp only [paddedRun, if_neg h, mulWithCost_work]
  have he : paddedSize n ^ 3 = 8 ^ Nat.clog 2 n := by
    rw [paddedSize, ← pow_mul, Nat.mul_comm _ 3, pow_mul]
    rfl
  obtain ⟨hl,hu⟩ := paddedSize_bounds (Nat.pos_of_ne_zero h)
  obtain ⟨hc,hd⟩ := mulCount_bounds (Nat.clog 2 n)
  rw [← he] at hc hd
  exact ⟨(Nat.pow_le_pow_left hl 3).trans hc, hd.trans (by
    have := Nat.pow_le_pow_left hu.le 3
    nlinarith)⟩

theorem padded_strassen_bounds (A B : Matrix (Fin n) (Fin n) R) :
    (n : ℝ) ^ Real.logb 2 7 ≤ ((paddedRun (strassenWithCost R) A B).work : ℝ) ∧
    ((paddedRun (strassenWithCost R) A B).work : ℝ) ≤ 49 * (n : ℝ) ^ Real.logb 2 7 := by
  have hp : 0 < Real.logb 2 7 := Real.logb_pos (by norm_num) (by norm_num)
  by_cases h : n = 0
  · simp [paddedRun, h, Real.zero_rpow hp.ne']
  simp only [paddedRun, if_neg h, strassenWithCost_work]
  have he : (paddedSize n : ℝ) ^ Real.logb 2 7 = (7 : ℝ) ^ Nat.clog 2 n := by
    rw [paddedSize, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_pow_comm (by norm_num)]
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  obtain ⟨hl,hu⟩ := paddedSize_bounds (Nat.pos_of_ne_zero h)
  have hc : (7 : ℝ) ^ Nat.clog 2 n ≤ strassenCount (Nat.clog 2 n) ∧
      (strassenCount (Nat.clog 2 n) : ℝ) ≤ 7 * (7 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast strassenCount_bounds (Nat.clog 2 n)
  rw [← he] at hc
  refine ⟨(Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hl) hp.le).trans hc.1, ?_⟩
  have hm : (paddedSize n : ℝ) ^ Real.logb 2 7 ≤ (2 * (n : ℝ)) ^ Real.logb 2 7 :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu.le) hp.le
  rw [Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at hm
  linarith [hc.2]

end CLRS.Chapter04.MatrixExecution
