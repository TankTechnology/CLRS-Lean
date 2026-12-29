import CLRSLean.FourthEdition.Chapter_33

open CLRS

-- Both points are assigned to cluster zero. The unused center is reset to zero.
example (P : Fin 2 → ℝ) :
    let C : KMeans.Clustering 2 2 ℝ := ⟨fun _ => 0, fun _ => 7⟩
    (KMeans.updateStep P C).centroid 1 = 0 ∧
      KMeans.kMeansCost P (KMeans.updateStep P C) ≤ KMeans.kMeansCost P C := by
  refine ⟨?_, KMeans.updateStep_cost_le _ _⟩
  simp [KMeans.updateStep, KMeans.clusterMean, KMeans.cluster, KMeans.mean]

-- The upper endpoint η = 1/2 and an empty time horizon are allowed.
example (m : Fin 0 → Fin 1 → ℝ) :
    MultiplicativeWeights.totalExpectedLoss (1 / 2) m ≤
      (1 + 1 / 2) * MultiplicativeWeights.expertLoss m 0 + Real.log 1 / (1 / 2) := by
  simpa using (MultiplicativeWeights.totalExpectedLoss_le (m := m) (η := 1/2) (i := 0)
    (by decide) (by norm_num) le_rfl (by intro t; exact Fin.elim0 t))
