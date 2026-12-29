import CLRSLean.FourthEdition.Chapter_33

open CLRS.KMeans CLRS.GradientDescent

private def points (i : ℕ) : ℝ := if i = 0 then 0 else 2

example : sumSqDist points {0, 1} 1 ≤ sumSqDist points {0, 1} 0 := by
  have h := CLRS.KMeans.mean_minimizes_sumSqDist points {0, 1} 0
  have hm : mean points {0, 1} = 1 := by norm_num [mean, points]
  rwa [hm] at h

example (c : ℝ) : sumSqDist points {1, 2} (mean points {1, 2}) ≤ sumSqDist points {1, 2} c ∧
    sumSqDist points ∅ (mean points ∅) ≤ sumSqDist points ∅ c :=
  ⟨mean_minimizes_sumSqDist _ _ _, mean_minimizes_sumSqDist _ _ _⟩

-- A single step with an arbitrary comparator retains the fixed-step error term.
example (x z : ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ y, DifferentiableAt ℝ f y) (hG : ∀ y, ‖gradient f y‖ ≤ 2) :
    f (avgIterate 1 x f 1) - f z ≤ ‖x - z‖ ^ 2 / 2 + 2 := by
  have h := CLRS.GradientDescent.avgIterate_suboptimality_le
    (x₀ := x) (xstar := z) (η := 1) (K := 1) hf hd (by norm_num) hG (by decide)
  norm_num at h ⊢
  exact h

example : ¬ 0 < (0 : ℕ) := by decide
