import CLRSLean.FourthEdition.Chapter_15.Section_15_1_Activity_Selection.Iterative

open CLRS.ActivitySelection

#check TextbookActivity
#check greedySelectIterative_eq_greedySelect
#check greedySelectIterative_maxCardinality
#check greedySelectIterativeCost_steps

example :
    greedySelectIterative
      [{ start := 0, finish := 2 }, { start := 1, finish := 4 },
        { start := 3, finish := 5 }] =
      [{ start := 0, finish := 2 }, { start := 3, finish := 5 }] := by
  decide

example :
    (greedySelectIterativeCost
      [{ start := 0, finish := 2 }, { start := 1, finish := 4 },
        { start := 3, finish := 5 }]).2 = 3 := by
  decide

-- The first two activities tie in finish time. A third starts exactly on that boundary.
example : greedySelectIterative [⟨0,2⟩, ⟨1,2⟩, ⟨2,3⟩] = [⟨0,2⟩, ⟨2,3⟩] := by decide

example : MaxCardinality [⟨0,2⟩, ⟨1,2⟩, ⟨2,3⟩]
    (greedySelectIterative [⟨0,2⟩, ⟨1,2⟩, ⟨2,3⟩]) :=
  greedySelectIterative_maxCardinality (by simp [FinishSorted])
    (by simp [TextbookInput, TextbookValid])

example : (greedySelectIterativeCost [⟨0,2⟩, ⟨1,2⟩, ⟨2,3⟩]).2 = 3 :=
  greedySelectIterativeCost_steps _
