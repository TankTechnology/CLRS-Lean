import CLRSLean.FourthEdition.Chapter_22.Section_22_4_Difference_Constraints

open CLRS.Chapter24.WeightedGraph

private def system (b : ℝ) : DiffConstraintSystem Unit :=
  ⟨{((),())}, fun _ _ => b⟩

example : (system 0).constraintGraph.NoNegCycle := by
  apply (system 0).diffConstraint_feasible_iff_noNegCycle.mp
  exact ⟨fun _ => 0, by simp [DiffConstraintSystem.IsFeasible, system]⟩

example : ¬ (system (-1)).constraintGraph.NoNegCycle := by
  intro hn
  obtain ⟨x,hx⟩ := (system (-1)).diffConstraint_feasible_iff_noNegCycle.mpr hn
  have h := hx () () (by simp [system])
  norm_num [system] at h
