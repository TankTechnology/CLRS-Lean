import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_05

/-! # Chapter 5 flagship trust surface -/

#check CLRS.Chapter05.randomizeInPlace_uniform
#check CLRS.Chapter05.fisherYates_uniform
#check CLRS.Chapter05.fisherYates_first_uniform
#check CLRS.Chapter05.indicator_expectation_eq_probability
#check CLRS.Chapter05.hiringExpectationBridge
#check CLRS.Chapter05.randomizedExpectedHiringCost_eq
#check CLRS.Chapter05.randomizedExpectedHiringCost_isBigO_log
#check CLRS.Chapter05.expectedLongestStreak_lowerBound
#check CLRS.Chapter05.OnlineHiring.probHireBest_asymptotic

#assert_axioms CLRS.Chapter05.randomizeInPlace_uniform
#assert_axioms CLRS.Chapter05.fisherYates_uniform
#assert_axioms CLRS.Chapter05.fisherYates_first_uniform
#assert_axioms CLRS.Chapter05.indicator_expectation_eq_probability
#assert_axioms CLRS.Chapter05.hiringExpectationBridge
#assert_axioms CLRS.Chapter05.randomizedExpectedHiringCost_eq
#assert_axioms CLRS.Chapter05.randomizedExpectedHiringCost_isBigO_log
#assert_axioms CLRS.Chapter05.expectedLongestStreak_le
#assert_axioms CLRS.Chapter05.expectedLongestStreak_lowerBound
#assert_axioms CLRS.Chapter05.OnlineHiring.probHireBest_asymptotic

example : CLRS.Chapter05.hireAssistant [3, 1, 4, 1, 5, 9, 2, 6] = 4 := by
  decide

open CLRS.Chapter05 in
example (n : Nat) : uniformPermutationExpectedHires n = expectedHires n :=
  CLRS.Chapter05.hiringExpectationBridge n

-- §5.1 The hiring problem
#assert_axioms CLRS.Chapter05.expectedHiresByIndicators_eq_harmonic
open CLRS.Chapter05 in
example (n : ℕ) :
    expectedHiresByIndicators n = CLRS.Chapter05.harmonic n :=
  CLRS.Chapter05.expectedHiresByIndicators_eq_harmonic n

-- §5.2 Indicator random variables
#assert_axioms CLRS.Chapter05.expectedFixedPoints_eq_one
example {n : ℕ} :
    0 < n →
      (CLRS.Probability.fintypeExpect fun π : Equiv.Perm (Fin n) =>
        ∑ i : Fin n, CLRS.Probability.indicator (π i = i)) = 1 :=
  CLRS.Chapter05.expectedFixedPoints_eq_one

-- §5.4 Probabilistic analysis and further uses of indicator random variables
#assert_axioms CLRS.Chapter05.OnlineHiring.probHireBest_eq
open CLRS.Chapter05 in
example (n k : ℕ) :
    0 < k →
      k ≤ n →
        OnlineHiring.probHireBest n k =
          (k : ℝ) / n * ((_root_.harmonic (n - 1) : ℝ) - (_root_.harmonic (k - 1) : ℝ)) :=
  CLRS.Chapter05.OnlineHiring.probHireBest_eq n k

-- §5.3
example :
    ∀ (n : ℕ) (sigma : Equiv.Perm (Fin n)),
      (CLRS.Probability.fintypeExpect fun choices =>
          CLRS.Probability.indicator (CLRS.Chapter05.fisherYates choices = sigma)) =
        1 / ↑(Fintype.card (Equiv.Perm (Fin n))) :=
  CLRS.Chapter05.fisherYates_uniform

-- §5.4
example :
    Filter.Tendsto
      (fun n => CLRS.Chapter05.OnlineHiring.probHireBest n (CLRS.Chapter05.OnlineHiring.optThreshold n))
      Filter.atTop (nhds (1 / CLRS.Chapter05.OnlineHiring.e0)) :=
  CLRS.Chapter05.OnlineHiring.probHireBest_asymptotic

-- §5.4
#assert_axioms CLRS.Chapter05.expectedCollisions_eq
example :
    ∀ {k n : ℕ}, 0 < n → CLRS.Chapter05.expectedCollisions k n = ↑k * (↑k - 1) / (2 * ↑n) :=
  CLRS.Chapter05.expectedCollisions_eq

-- §5.4
example :
    ∀ (n : ℕ), 16 ≤ n → Real.logb 2 ↑n / 8 ≤ CLRS.Chapter05.expectedLongestStreak n :=
  CLRS.Chapter05.expectedLongestStreak_lowerBound

-- §5.4
#assert_axioms CLRS.Chapter05.OnlineHiring.optimalThreshold_iff
example :
    ∀ {n k : ℕ},
      1 ≤ k →
        k ≤ n →
          (CLRS.Chapter05.OnlineHiring.OptimalThreshold n k ↔
            (1 < k → 1 ≤ CLRS.Chapter05.OnlineHiring.tailMass n (k - 1)) ∧
              (k < n → CLRS.Chapter05.OnlineHiring.tailMass n k ≤ 1)) :=
  CLRS.Chapter05.OnlineHiring.optimalThreshold_iff
