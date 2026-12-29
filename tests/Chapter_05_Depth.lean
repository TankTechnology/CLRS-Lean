import CLRSLean.FourthEdition.Chapter_05

open CLRS.Chapter05 Filter

example : CLRS.Probability.fintypeExpect (fun c : ChoiceVector 3 =>
    CLRS.Probability.indicator (fisherYates c = Equiv.swap (0 : Fin 3) 1)) = 1 / 6 ∧
    CLRS.Probability.fintypeExpect (fun c : ChoiceVector 0 =>
    CLRS.Probability.indicator (fisherYates c = Equiv.refl (Fin 0))) = 1 := by
  constructor <;> rw [CLRS.Chapter05.fisherYates_uniform] <;>
    norm_num [Fintype.card_perm, Nat.factorial]

open CLRS.Chapter05.OnlineHiring in
example : Tendsto (fun m : Nat => probHireBest (2*m) (optThreshold (2*m)))
    atTop (nhds (1 / e0)) :=
  CLRS.Chapter05.OnlineHiring.probHireBest_asymptotic.comp
    (tendsto_atTop_mono (fun m => show m ≤ 2*m by omega) tendsto_id)

-- Finite optimality is a separate question from convergence along a subsequence.
open CLRS.Chapter05.OnlineHiring in
example : probHireBest 5 1 < probHireBest 5 2 := by
  rw [probHireBest_eq 5 1 (by decide) (by decide), probHireBest_eq 5 2 (by decide) (by decide)]
  norm_num [_root_.harmonic, Finset.sum_range_succ]

-- Every assignment collides, yet the expected number of pairs exceeds one.
example : (∀ a : Fin 3 → Fin 2, ¬ Function.Injective a) ∧
    expectedCollisions 3 2 = 3 / 2 ∧ expectedCollisions 1 2 = 0 := by
  refine ⟨fun a hi => ?_, ?_, ?_⟩
  · have h := Fintype.card_le_of_injective a hi
    simp at h
  all_goals
    rw [CLRS.Chapter05.expectedCollisions_eq (by decide)]
    norm_num

example : 1 / 2 ≤ expectedLongestStreak 16 ∧ expectedLongestStreak 16 ≤ 6 := by
  have hlo := CLRS.Chapter05.expectedLongestStreak_lowerBound 16 (by decide)
  have hhi := CLRS.Chapter05.expectedLongestStreak_le 16
  have hl : Real.logb 2 16 = 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : Nat) by norm_num, Real.logb_pow, Real.logb_self_eq_one
      (by norm_num : (1 : ℝ) < 2)]
    norm_num
  norm_num [hl] at hlo hhi
  exact ⟨hlo,hhi⟩

example : ¬ (16 : Nat) ≤ 15 := by decide
