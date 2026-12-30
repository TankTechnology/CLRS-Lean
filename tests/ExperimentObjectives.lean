import CLRSLean.Experiments.Objectives
import CLRSLean.Audit.Axioms

#assert_axioms CLRS.Experiments.Lloyd.objective_embed
#assert_axioms CLRS.Experiments.Lloyd.snapshots_eq
#assert_axioms CLRS.Experiments.Lloyd.history_eq
#assert_axioms CLRS.Experiments.Lloyd.history_nonincreasing
#assert_axioms CLRS.Experiments.Selection.comparisonBranches_length
#assert_axioms CLRS.Experiments.Selection.meanComparisons_eq
#assert_axioms CLRS.Experiments.Selection.meanComparisons_eq_expectation
#assert_axioms CLRS.Experiments.Selection.meanComparisons_le

open CLRS.Experiments CLRS.KMeans

private def tied : Clustering 3 2 ℚ := ⟨fun _ => 1, ![0,2]⟩
private def points : Fin 3 → ℚ := ![1,1,0]

-- Equal distances choose cluster zero. The other cluster is initially empty.
example : Lloyd.history points (by decide) tied 4 = [6, 2 / 3, 0, 0, 0] ∧
    ((Lloyd.snapshots points (by decide) tied 4)[1]?).map (fun c => c.centroid 1) = some 0 := by
  native_decide

example (m : ℕ) :
    (Lloyd.history points (by decide) tied m).Pairwise (· ≥ ·) :=
  Lloyd.history_nonincreasing _ _ _ _

example : Lloyd.history points (by decide) tied 0 = [6] := by native_decide

example :
    Lloyd.history (n := 0) (k := 1) Fin.elim0 (by decide) ⟨Fin.elim0, ![7]⟩ 2 =
      [0, 0, 0] := by native_decide

-- The middle pivot completes immediately. A uniform average over the leaves
-- of this tree would give that pivot the wrong probability.
example : Selection.comparisonBranches 1 [1,2,3] = [21 / 2, 5, 17 / 2] ∧
    Selection.meanComparisons 1 [1,2,3] = 8 := by native_decide

-- Equal keys at distinct positions each receive their own share of mass.
example : Selection.comparisonBranches 2 [1,1,3,0] = [7, 7, 35 / 3, 44 / 3] ∧
    Selection.meanComparisons 2 [1,1,3,0] = 121 / 12 := by native_decide

-- The measured work can be positive even when a rank is out of bounds.
example : Selection.meanComparisons 12 [1,2] = 9 / 2 ∧
    Selection.meanComparisons 0 [] = 0 := by native_decide

example (k : ℕ) (xs : List ℕ) :
    Selection.meanComparisons k xs ≤ 8 * xs.length :=
  Selection.meanComparisons_le k xs
