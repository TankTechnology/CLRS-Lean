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

universe u

-- §33.1 Clustering
open CLRS.KMeans in
example {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {n k : ℕ}
    (P : Fin n → E) (C : Clustering n k E) (hk : 0 < k) :
    kMeansCost P (updateStep P (assignStep P C hk)) ≤
      kMeansCost P C :=
  CLRS.KMeans.lloyd_iteration_cost_le P C hk

-- §33.2 Multiplicative-weights algorithms
open CLRS.MultiplicativeWeights in
example {T n : ℕ} {η : ℝ} {m : Fin T → Fin n → ℝ} {i : Fin n} :
    0 < n →
      0 < η →
        η ≤ 1 / 2 →
          (∀ (t : Fin T) (j : Fin n), m t j ∈ Set.Icc 0 1) →
            totalExpectedLoss η m ≤
              (1 + η) * expertLoss m i + Real.log ↑n / η :=
  CLRS.MultiplicativeWeights.totalExpectedLoss_le

universe depthU1 depthU2

-- §33.1
#assert_axioms CLRS.KMeans.mean_minimizes_sumSqDist
example :
    ∀ {E : Type depthU1} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {α : Type depthU2}
      (P : α → E) (S : Finset α) (c : E),
      CLRS.KMeans.sumSqDist P S (CLRS.KMeans.mean P S) ≤ CLRS.KMeans.sumSqDist P S c :=
  CLRS.KMeans.mean_minimizes_sumSqDist

-- §33.3
example :
    ∀ {E : Type depthU1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {x₀ xstar : E} {η G : ℝ} {f : E → ℝ},
      ConvexOn ℝ Set.univ f →
        (∀ (y : E), DifferentiableAt ℝ f y) →
          0 < η →
            (∀ (y : E), ‖gradient f y‖ ≤ G) →
              ∀ {K : ℕ},
                0 < K →
                  f (CLRS.GradientDescent.avgIterate η x₀ f K) - f xstar ≤
                    ‖x₀ - xstar‖ ^ 2 / (2 * η * ↑K) + η * G ^ 2 / 2 :=
  CLRS.GradientDescent.avgIterate_suboptimality_le

-- §33.1
#assert_axioms CLRS.KMeans.Rational.run_cost_le
example :
    ∀ {n k : ℕ} (p : Fin n → ℚ) (hk : 0 < k) (C : CLRS.KMeans.Clustering n k ℚ) (m : ℕ),
      CLRS.KMeans.kMeansCost (fun i => ↑(p i)) (CLRS.KMeans.Rational.embed (CLRS.KMeans.Rational.run p hk C m)) ≤
        CLRS.KMeans.kMeansCost (fun i => ↑(p i)) (CLRS.KMeans.Rational.embed C) :=
  CLRS.KMeans.Rational.run_cost_le
