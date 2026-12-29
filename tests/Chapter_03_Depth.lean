import CLRSLean.FourthEdition.Chapter_03
import CLRSLean.FourthEdition.Chapter_05

open CLRS.Chapter03 Filter

-- The shared threshold applies to magnitudes even for an everywhere negative slope.
example : isBigTheta (fun n => -2 * (n : ℝ)) (fun n => (n : ℝ)) := by
  apply (CLRS.Chapter03.isBigTheta_iff_sharedThreshold _ _).mpr
  refine ⟨2,2,by norm_num,by norm_num,0,?_⟩
  intro n _
  simp [abs_mul]

-- Changing base on both sides preserves the two constants and the common threshold.
example : isBigTheta (fun n => Real.logb 2 n.factorial)
    (fun n => (n : ℝ) * Real.logb 2 n) := by
  obtain ⟨a,b,ha,hb,n₀,h⟩ := (CLRS.Chapter03.isBigTheta_iff_sharedThreshold _ _).mp
    CLRS.Chapter03.isBigTheta_log_factorial
  apply (CLRS.Chapter03.isBigTheta_iff_sharedThreshold _ _).mpr
  refine ⟨a,b,ha,hb,n₀,?_⟩
  intro n hn
  have hp : 0 ≤ |Real.log 2| := abs_nonneg _
  simp only [Real.logb, ← mul_div_assoc, abs_div]
  exact ⟨div_le_div_of_nonneg_right (h n hn).1 hp, div_le_div_of_nonneg_right (h n hn).2 hp⟩

example : Real.logb 2 (Nat.factorial 1) = 0 := by simp

-- Reuse the analytic limit on the expectation over permutations.
example : Tendsto (fun n : ℕ => CLRS.Chapter05.uniformPermutationExpectedHires n / Real.log n)
    atTop (nhds 1) := by
  simp_rw [CLRS.Chapter05.uniformPermutationExpectedHires_eq_harmonic,
    CLRS.Chapter05.harmonic_eq_mathlib_harmonic]
  have hz : ∀ᶠ n : ℕ in atTop, (fun i : ℕ => Real.log i) n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  exact (Asymptotics.isEquivalent_iff_tendsto_one hz).mp
    CLRS.Chapter03.isEquivalent_harmonic_log

example : 1 / 13 < robbinsAlpha 1 ∧ robbinsAlpha 1 < 1 / 12 ∧
    1 = Real.sqrt (2 * Real.pi) * (1 / Real.exp 1) * Real.exp (robbinsAlpha 1) := by
  have hb := CLRS.Chapter03.robbinsAlpha_bounds 0
  have he := factorial_eq_stirling_mul_exp_robbinsAlpha 0
  norm_num at hb he ⊢
  exact ⟨hb.1,hb.2,he⟩

example : (CLRS.Chapter03.factorialLogMain 2 + 1 / 25) / Real.log 2 <
    Real.logb 2 (Nat.factorial 2) := by
  have h := (CLRS.Chapter03.factorial_logb_bounds 2 (by decide)).1
  norm_num at h ⊢
  exact h
