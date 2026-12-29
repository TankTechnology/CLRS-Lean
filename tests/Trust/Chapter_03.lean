import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_03

/-! # Chapter 3 flagship trust surface -/

#check CLRS.Chapter03.isBigTheta_iff_sharedThreshold
#check CLRS.Chapter03.isBigTheta_log_factorial
#check CLRS.Chapter03.isLittleO_lgStar_log
#check CLRS.Chapter03.isBigTheta_iff_clrs
#check CLRS.Chapter03.polynomial_isBigTheta_degree
#check CLRS.Chapter03.complete_growth_hierarchy
#check CLRS.Chapter03.factorial_eq_stirling_mul_exp_robbinsAlpha
#check CLRS.Chapter03.robbinsAlpha_bounds

#assert_axioms CLRS.Chapter03.isBigTheta_iff_sharedThreshold
#assert_axioms CLRS.Chapter03.isBigTheta_log_factorial
#assert_axioms CLRS.Chapter03.isLittleO_lgStar_log
#assert_axioms CLRS.Chapter03.isBigTheta_iff_clrs
#assert_axioms CLRS.Chapter03.polynomial_isBigTheta_degree
#assert_axioms CLRS.Chapter03.complete_growth_hierarchy
#assert_axioms CLRS.Chapter03.factorial_eq_stirling_mul_exp_robbinsAlpha
#assert_axioms CLRS.Chapter03.robbinsAlpha_bounds

open Filter CLRS.Chapter03 in
example {f g : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    isBigTheta f g ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
        0 ≤ f n ∧ 0 ≤ g n ∧ c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n :=
  CLRS.Chapter03.isBigTheta_iff_clrs hf hg

-- §3.2 Asymptotic notation: formal definitions
#assert_axioms CLRS.Chapter03.isLittleO_iff_clrs_strict
open CLRS.Chapter03 in
example {f g : ℕ → ℝ} :
    (∀ᶠ (n : ℕ) in Filter.atTop, 0 ≤ f n) →
      (∀ᶠ (n : ℕ) in Filter.atTop, 0 < g n) →
        (isLittleO f g ↔
          ∀ (c : ℝ), 0 < c → ∃ n₀, ∀ (n : ℕ), n₀ ≤ n → 0 ≤ f n ∧ f n < c * g n) :=
  CLRS.Chapter03.isLittleO_iff_clrs_strict

-- §3.3 Standard notations and common functions
open CLRS.Chapter03 in
example :
    (isLittleO (fun n => ↑(lgStar n)) fun n => Real.log ↑n) ∧
      (isLittleO (fun _ => 1) fun n => Real.log ↑n) ∧
        (isLittleO (fun n => Real.log (Real.log ↑n)) fun n => Real.log ↑n) ∧
          (isLittleO (fun n => Real.log ↑n) fun n => ↑n) ∧
            (∀ {a b : ℝ}, a < b → isLittleO (fun n => ↑n ^ a) fun n => ↑n ^ b) ∧
              (∀ (a : ℝ), isLittleO (fun n => ↑n ^ a) nPowLog) ∧
                (isLittleO nPowLog fun n => 2 ^ n) ∧
                  (isLittleO (fun n => 2 ^ n) fun n => ↑n.factorial) ∧
                    isLittleO (fun n => ↑n.factorial) fun n => ↑n ^ n :=
  CLRS.Chapter03.complete_growth_hierarchy

-- §3.2
example :
    ∀ (f g : ℕ → ℝ),
      CLRS.Chapter03.isBigTheta f g ↔
        ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀, ∀ (n : ℕ), n₀ ≤ n → c₁ * |g n| ≤ |f n| ∧ |f n| ≤ c₂ * |g n| :=
  CLRS.Chapter03.isBigTheta_iff_sharedThreshold

-- §3.3
example :
    CLRS.Chapter03.isBigTheta (fun n => Real.log ↑n.factorial) fun n => ↑n * Real.log ↑n :=
  CLRS.Chapter03.isBigTheta_log_factorial

-- §3.3
#assert_axioms CLRS.Chapter03.isEquivalent_harmonic_log
example :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (harmonic n : ℝ)) fun n : ℕ => Real.log ↑n :=
  CLRS.Chapter03.isEquivalent_harmonic_log

-- §3.3
example :
    ∀ (n : ℕ),
      1 / (12 * ↑(n + 1) + 1) < CLRS.Chapter03.robbinsAlpha (n + 1) ∧
        CLRS.Chapter03.robbinsAlpha (n + 1) < 1 / (12 * ↑(n + 1)) :=
  CLRS.Chapter03.robbinsAlpha_bounds

-- §3.3
#assert_axioms CLRS.Chapter03.factorial_logb_bounds
example :
    ∀ (n : ℕ),
      1 ≤ n →
        (CLRS.Chapter03.factorialLogMain n + 1 / (12 * ↑n + 1)) / Real.log 2 < Real.logb 2 ↑n.factorial ∧
          Real.logb 2 ↑n.factorial < (CLRS.Chapter03.factorialLogMain n + 1 / (12 * ↑n)) / Real.log 2 :=
  CLRS.Chapter03.factorial_logb_bounds
