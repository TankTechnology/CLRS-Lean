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

open KMeans in
example :
    let P : Fin 2 → ℝ := fun _ => 3
    let C : Clustering 2 2 ℝ := ⟨id, fun _ => 7⟩
    kMeansCost P (updateStep P (assignStep P C (by decide))) ≤ kMeansCost P C :=
  lloyd_iteration_cost_le _ _ (by decide)

private noncomputable def crossingLoss (t i : Fin 2) : ℝ := if t = i then 0 else 1

-- Each round has a different winner. Expert zero incurs one unit in total.
open MultiplicativeWeights in
example : expertLoss crossingLoss 0 = 1 ∧
    totalExpectedLoss (1/2) crossingLoss ≤ (1 + 1/2) * 1 + Real.log 2 / (1/2) := by
  have h : expertLoss crossingLoss 0 = 1 := by
    norm_num [expertLoss, Finset.sum_range_succ, dayLoss, crossingLoss]
  refine ⟨h, ?_⟩
  have bound := totalExpectedLoss_le (m := crossingLoss) (i := 0) (η := 1/2)
    (by decide) (by norm_num) le_rfl (by
      intro t i
      unfold crossingLoss
      split <;> norm_num)
  simpa [h] using bound
