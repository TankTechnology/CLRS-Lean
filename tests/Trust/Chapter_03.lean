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
