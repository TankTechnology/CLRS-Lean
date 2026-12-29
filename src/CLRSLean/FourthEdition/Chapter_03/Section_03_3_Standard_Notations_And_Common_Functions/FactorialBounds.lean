import CLRSLean.FourthEdition.Chapter_03.Section_03_2_Standard_Functions.Robbins

/-!
# Finite logarithmic factorial bounds

Taking the logarithm of Robbins' identity isolates a remainder at every
positive index. Dividing by the positive logarithm of two gives bounds in
the units used by binary comparison trees.
-/

namespace CLRS.Chapter03

/-- The main term includes the half-logarithmic correction. -/
noncomputable def factorialLogMain (n : ℕ) : ℝ :=
  n * (Real.log n - 1) + Real.log (2 * Real.pi * n) / 2

private theorem factorial_log_identity (n : ℕ) (hn : 1 ≤ n) :
    Real.log n.factorial = factorialLogMain n + robbinsAlpha n := by
  obtain _ | n := n
  · omega
  have hp := Real.pi_pos
  rw [factorial_eq_stirling_mul_exp_robbinsAlpha, Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_exp]
  unfold factorialLogMain
  push_cast
  ring

/-- A strict two-sided remainder bound at each positive index. -/
theorem factorial_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) < Real.log n.factorial - factorialLogMain n ∧
      Real.log n.factorial - factorialLogMain n < 1 / (12 * (n : ℝ)) := by
  rw [factorial_log_identity n hn, add_sub_cancel_left]
  obtain _ | n := n
  · omega
  exact robbinsAlpha_bounds n

/-- Lower and upper estimates in base two with both correction terms retained. -/
theorem factorial_logb_bounds (n : ℕ) (hn : 1 ≤ n) :
    (factorialLogMain n + 1 / (12 * n + 1)) / Real.log 2 < Real.logb 2 n.factorial ∧
      Real.logb 2 n.factorial < (factorialLogMain n + 1 / (12 * n)) / Real.log 2 := by
  obtain ⟨hl, hu⟩ := factorial_log_bounds n hn
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  constructor <;> apply (div_lt_div_iff_of_pos_right hp).mpr <;> linarith

end CLRS.Chapter03
