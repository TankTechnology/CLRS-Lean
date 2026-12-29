import CLRSLean.FourthEdition.Chapter_05.Section_05_4_Probabilistic_Analysis.OnlineHiring
open CLRS.Chapter05.OnlineHiring

/- The threshold used in the asymptotic success theorem can be suboptimal
   for a fixed population. The limit theorem itself is unaffected. -/
example : optThreshold 5 = 1 ∧
    probHireBest 5 (optThreshold 5) = 5 / 12 ∧
    probHireBest 5 2 = 13 / 30 ∧
    probHireBest 5 (optThreshold 5) < probHireBest 5 2 := by
  have hk : optThreshold 5 = 1 := by
    unfold optThreshold
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) e0_pos.le)]
    constructor
    · rw [le_div_iff₀ e0_pos]
      norm_num [e0]
      linarith [Real.exp_one_lt_three]
    · rw [div_lt_iff₀ e0_pos]
      norm_num [e0]
      linarith [Real.exp_one_gt_d9]
  rw [hk, probHireBest_eq 5 1 (by decide) (by decide),
    probHireBest_eq 5 2 (by decide) (by decide)]
  norm_num [harmonic, Finset.sum_range_succ]

-- Sampling the entire population leaves no candidate to hire.
example (n : ℕ) (hn : 0 < n) : probHireBest n n = 0 := by
  rw [probHireBest_eq n n hn le_rfl, sub_self, mul_zero]
