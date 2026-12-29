import CLRSLean.FourthEdition.Chapter_04

open CLRS.Chapter04

-- At depth zero, a homogeneous recurrence retains the initial value.
-- At depth three there are eight copies of that value.
example (T : ℕ → ℝ) (h : ∀ k, T (k + 1) = 2 * T k) :
    T 0 = 2 ^ (0 : ℕ) * T 0 ∧ T 3 = 8 * T 0 := by
  have expand := exactPower_expansion 2 T (fun _ => 0) (by simpa using h)
  constructor
  · simpa only [mul_zero, Finset.sum_const_zero, add_zero] using expand 0
  · have h3 := expand 3
    norm_num at h3
    exact h3

-- Rounding a non-power changes the last branch size.
example (T f : ℕ → ℝ) (h : CeilDivideRecurrence 2 2 f T) :
    T 5 = 2 * T 3 + f 5 := by
  simpa using h.step 5

example (T f : ℕ → ℝ) (h : FloorDivideRecurrence 2 2 f T) :
    T 5 = 2 * T 2 + f 5 := by
  simpa using h.step 5

-- Induction must start at zero, even if the step is an equality.
example (T : ℕ → ℝ) (h0 : T 0 ≤ 3) (hs : ∀ n, T (n+1) ≤ T n + 2) :
    IsUpperBound T (fun n => 3 + 2 * n) := by
  apply substitution_upper_bound
  · simpa using h0
  · intro n ih
    push_cast
    linarith [hs n]
