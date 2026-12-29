import CLRSLean.FourthEdition.Chapter_15.Section_15_2_Greedy_Meta.ActivitySelection

open CLRS

#check GreedyMeta.GreedyChoiceProperty
#check GreedyMeta.OptimalSubstructure
#check GreedyMeta.activityGreedyChoiceProperty
#check GreedyMeta.activityOptimalSubstructure
#check GreedyMeta.activityGsolve_maxCardinality
#check GreedyMeta.activityGsolve_eq_greedySelect
#check GreedyMeta.greedySelect_maxCardinality_via_meta

example :
    GreedyMeta.activitySize
      (⟨[{ start := 0, finish := 2 }, { start := 3, finish := 5 }], by
        simp [ActivitySelection.FinishSorted]⟩ : GreedyMeta.SortedActivityProblem) = 2 := by
  decide

open GreedyMeta ActivitySelection

-- The generic base case and a tied initial choice use the same optimality proof.
private def vacant : SortedActivityProblem := ⟨[], by simp [FinishSorted]⟩
private def tied : SortedActivityProblem :=
  ⟨[⟨0,2⟩, ⟨1,2⟩, ⟨2,3⟩], by simp [FinishSorted]⟩

example : MaxCardinality vacant.1 [] := by
  have h : MaxCardinality vacant.1 (gsolve activityGreedyProblem vacant) :=
    GreedyMeta.gsolve_optimal activityGreedyProblem vacant
  rw [activityGsolve_eq_greedySelect] at h
  simpa [vacant, greedySelect] using h

example : MaxCardinality tied.1 [⟨0,2⟩, ⟨2,3⟩] := by
  have h : MaxCardinality tied.1 (gsolve activityGreedyProblem tied) :=
    GreedyMeta.gsolve_optimal activityGreedyProblem tied
  rw [activityGsolve_eq_greedySelect] at h
  simpa [tied, greedySelect, activitiesAfter] using h
