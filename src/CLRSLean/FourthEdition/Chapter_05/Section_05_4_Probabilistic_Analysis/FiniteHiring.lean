import CLRSLean.FourthEdition.Chapter_05.Section_05_4_Probabilistic_Analysis.OnlineHiring

/-!
# Exact finite hiring thresholds

For a uniform arrival order, compare consecutive sample sizes by subtracting
their success probabilities. The harmonic tail decreases, so checking both
neighbors suffices for global optimality among the positive sample sizes.
The endpoints have only one neighbor. The weak inequalities allow ties.
-/

namespace CLRS.Chapter05.OnlineHiring

/-- Harmonic tail after observing the first k applicants. -/
noncomputable def tailMass (n k : ℕ) : ℝ :=
  (_root_.harmonic (n - 1) : ℝ) - (_root_.harmonic k : ℝ)

/-- The discrete gain, scaled by the population size. -/
theorem probHireBest_gain {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n : ℝ) * (probHireBest n (k + 1) - probHireBest n k) = tailMass n k - 1 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have he : (_root_.harmonic k : ℝ) =
      (_root_.harmonic (k - 1) : ℝ) + (k : ℝ)⁻¹ := by
    have h := harmonic_succ (k - 1)
    rw [Nat.sub_add_cancel hk] at h
    rw [h]
    push_cast
    rfl
  rw [probHireBest_eq _ _ (by omega) hkn, probHireBest_eq _ _ hk hkn.le]
  simp only [tailMass, Nat.succ_sub_one, Nat.cast_succ, he]
  field_simp
  ring

private theorem tail_antitone (n : ℕ) : Antitone (tailMass n) := by
  have hm : Monotone (fun k => (_root_.harmonic k : ℝ)) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [harmonic_succ, Rat.cast_add, le_add_iff_nonneg_right]
    positivity
  exact fun _ _ h => sub_le_sub_left (hm h) _

private theorem gain_nonnegative {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    probHireBest n k ≤ probHireBest n (k + 1) ↔ 1 ≤ tailMass n k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left hn, probHireBest_gain hk hkn, sub_nonneg]

private theorem gain_nonpositive {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    probHireBest n (k + 1) ≤ probHireBest n k ↔ tailMass n k ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← sub_nonpos, ← mul_le_mul_iff_right₀ hn, mul_zero, probHireBest_gain hk hkn, sub_nonpos]

private theorem chain {lo hi : ℕ} {f : ℕ → ℝ} (h : lo ≤ hi)
    (step : ∀ i, lo ≤ i → i < hi → f i ≤ f (i + 1)) : f lo ≤ f hi := by
  induction hi, h using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    exact (ih (fun j hj hj' => step j hj (by omega))).trans (step i hi (by omega))

/-- Maximality among positive thresholds up to the population size. -/
def OptimalThreshold (n k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n → probHireBest n j ≤ probHireBest n k

/-- The harmonic tail crosses one at precisely the optimal thresholds. -/
theorem optimalThreshold_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    OptimalThreshold n k ↔
      (1 < k → 1 ≤ tailMass n (k - 1)) ∧ (k < n → tailMass n k ≤ 1) := by
  constructor
  · intro h
    constructor
    · intro hk'
      apply (gain_nonnegative (by omega : 1 ≤ k - 1) (by omega : k - 1 < n)).mp
      rw [Nat.sub_add_cancel hk]
      exact h _ (by omega) (by omega)
    · exact fun hn => (gain_nonpositive hk hn).mp (h _ (by omega) hn)
  · rintro ⟨hl,hr⟩ j hj hjn
    rcases le_total j k with hjk | hkj
    · apply chain (f := probHireBest n) hjk
      intro i hji hik
      exact (gain_nonnegative (by omega) (by omega)).mpr
        ((hl (by omega)).trans (tail_antitone n (by omega)))
    · apply neg_le_neg_iff.mp
      apply chain (f := fun i => -probHireBest n i) hkj
      intro i hki hij
      exact neg_le_neg ((gain_nonpositive (by omega) (by omega)).mpr
        ((tail_antitone n hki).trans (hr (by omega))))

end CLRS.Chapter05.OnlineHiring
