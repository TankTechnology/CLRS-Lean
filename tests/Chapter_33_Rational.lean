import CLRSLean.FourthEdition.Chapter_33.Section_33_1_Clustering.Rational
import CLRSLean.Audit.Axioms

open CLRS.KMeans CLRS.KMeans.Rational
#assert_axioms CLRS.KMeans.Rational.run_cost_le
#assert_axioms CLRS.KMeans.Rational.nearest_first

private def initial : Clustering 3 2 ℚ := ⟨fun _ => 1, ![0,2]⟩
private def points : Fin 3 → ℚ := ![1,1,0]

example : (run points (by decide) initial 0).assign 0 = 1 := by native_decide

example : (run points (by decide) initial 1).assign 0 = 0 ∧
    (run points (by decide) initial 1).centroid 0 = 2/3 ∧
    (run points (by decide) initial 1).centroid 1 = 0 := by native_decide

example : kMeansCost (fun i => (points i : ℝ)) (embed (run points (by decide) initial 3)) ≤
    kMeansCost (fun i => (points i : ℝ)) (embed initial) :=
  CLRS.KMeans.Rational.run_cost_le _ _ _ _
