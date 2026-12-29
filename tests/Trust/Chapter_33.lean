import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_33

/-! # Chapter 33 flagship trust surface -/

#check CLRS.KMeans.lloyd_iteration_cost_le
#check CLRS.MultiplicativeWeights.totalExpectedLoss_le
#check CLRS.GradientDescent.avgIterate_suboptimality_le

#assert_axioms CLRS.KMeans.lloyd_iteration_cost_le
#assert_axioms CLRS.MultiplicativeWeights.totalExpectedLoss_le
#assert_axioms CLRS.GradientDescent.avgIterate_suboptimality_le

#assert_axioms CLRS.GradientDescent.avgIterate_horizon_rate
#assert_axioms CLRS.GradientDescent.objectiveGap_tendsto_zero

open Filter CLRS.GradientDescent in
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xstar : E} {G : ℝ} (x₀ : E) (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ y, DifferentiableAt ℝ f y) (hG : ∀ y, ‖gradient f y‖ ≤ G)
    (hmin : ∀ y, f xstar ≤ f y) :
    Tendsto (fun K : ℕ => f (avgIterate (1 / Real.sqrt K) x₀ f K) - f xstar)
      atTop (nhds 0) :=
  CLRS.GradientDescent.objectiveGap_tendsto_zero x₀ hf hd hG hmin
