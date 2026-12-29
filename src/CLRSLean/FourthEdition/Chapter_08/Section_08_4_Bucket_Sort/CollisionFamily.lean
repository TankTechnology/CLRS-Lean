import CLRSLean.FourthEdition.Chapter_08.Section_08_4_Bucket_Sort

/-!
# Bucket work under pairwise collision bounds

A uniformly sampled seed can induce correlated bucket choices. Comparing
each pair to its collision probability under independent uniform assignment
is enough to control the expected quadratic occupancy term. The work bound
holds for any ranking function. Sorted output additionally requires the
usual cross-bucket ordering hypothesis.
-/

namespace CLRS.Chapter08

open CLRS.Probability

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {m n : Nat}

/-- Only the off-diagonal collision probabilities are constrained. -/
def CollisionBound (assign : Ω → Fin n → Fin m) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    fintypeExpect (fun seed => indicator (assign seed i = assign seed j)) ≤ 1 / (m : ℝ)

theorem collisionFamily_secondMoment_le (hm : 0 < m) (assign : Ω → Fin n → Fin m)
    (h : CollisionBound assign) :
    fintypeExpect (fun seed => bucketSecondMoment (assign seed)) ≤
      expectedBucketQuadraticCost m n := by
  rw [← expectedBucketQuadraticCost_eq_secondMoment hm]
  simp only [bucketSecondMoment_eq_collisions, fintypeExpect_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [expected_collision i j hm]
  by_cases he : i = j
  · subst j
    simp only [indicator, if_true]
    exact (fintypeExpect_const Fintype.card_ne_zero 1).le
  · rw [if_neg he]
    exact h i j he

private theorem execution_work_le (a : Fin n → Fin m) (rank : Fin n → Nat) :
    ((bucketSortByRankWithCost m (fun i => (a i : Nat)) rank (List.finRange n)).2 : ℝ) ≤
      2 * m + 6 * (n : ℝ) + 2 * bucketSecondMoment a := by
  have he : (bucketSortByRankCost m (fun i => (a i : Nat)) (List.finRange n) : ℝ) =
      (n : ℝ) + bucketSecondMoment a := by
    unfold bucketSortByRankCost bucketSecondMoment
    rw [List.length_finRange]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bucket_length_eq_card a j, bucketOccupancy_eq_card a j]
  have h := bucketSortByRankWithCost_work_le m (fun i => (a i : Nat)) rank
    (List.finRange n) (fun i _ => (a i).isLt)
  rw [List.length_finRange] at h
  have hc : ((bucketSortByRankWithCost m (fun i => (a i : Nat)) rank
      (List.finRange n)).2 : ℝ) ≤ 2 * (m : ℝ) + 4 * n +
        2 * (bucketSortByRankCost m (fun i => (a i : Nat)) (List.finRange n) : ℝ) := by
    exact_mod_cast h
  rw [he] at hc
  linarith

/-- The indexed execution has a linear setup and scan term plus the expected
charge for off-diagonal collisions. The rank may depend on the seed. -/
theorem collisionFamily_work_le (hm : 0 < m) (assign : Ω → Fin n → Fin m)
    (h : CollisionBound assign) (rank : Ω → Fin n → Nat) :
    fintypeExpect (fun seed =>
      ((bucketSortByRankWithCost m (fun i => (assign seed i : Nat))
        (rank seed) (List.finRange n)).2 : ℝ)) ≤
      2 * m + 8 * (n : ℝ) + 2 * n * (n - 1 : ℝ) / m := by
  apply le_trans (b := fintypeExpect fun seed =>
    2 * m + 6 * (n : ℝ) + 2 * bucketSecondMoment (assign seed))
  · unfold fintypeExpect
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun seed _ => execution_work_le (assign seed) (rank seed)) (by positivity)
  rw [fintypeExpect_add, fintypeExpect_const Fintype.card_ne_zero]
  have hmul : fintypeExpect (fun seed => 2 * bucketSecondMoment (assign seed)) =
      2 * fintypeExpect (fun seed => bucketSecondMoment (assign seed)) := by
    simp only [fintypeExpect, ← Finset.mul_sum, mul_div_assoc]
  rw [hmul]
  have hq := collisionFamily_secondMoment_le hm assign h
  unfold expectedBucketQuadraticCost at hq
  simp only [div_eq_mul_inv] at hq ⊢
  linarith

/-- One bucket per input position gives at most twelve work units per key. -/
theorem collisionFamily_square_work_le (hn : 0 < n) (assign : Ω → Fin n → Fin n)
    (h : CollisionBound assign) (rank : Ω → Fin n → Nat) :
    fintypeExpect (fun seed =>
      ((bucketSortByRankWithCost n (fun i => (assign seed i : Nat))
        (rank seed) (List.finRange n)).2 : ℝ)) ≤ 12 * (n : ℝ) := by
  apply (collisionFamily_work_le hn assign h rank).trans
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_right_comm (2 : ℝ) (n : ℝ) _, mul_div_cancel_right₀ _ hn']
  linarith

end CLRS.Chapter08
