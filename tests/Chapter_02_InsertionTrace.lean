import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_02

open CLRS.Chapter02 CLRS.Chapter02.InsertionTrace

#assert_axioms CLRS.Chapter02.InsertionTrace.run_correct
#assert_axioms line_counts
#assert_axioms sorted_trace
#assert_axioms descending_trace
#assert_axioms run_trace
#assert_axioms running_time

example : (run [3,1,2]).trace = [⟨2,1,1,true⟩, ⟨2,2,1,false⟩] := by decide
example : (counts [3,1,2]).shifts = 2 ∧ (counts [3,1,2]).whileLoopTests = 4 := by decide

example : insertionSortLineCounts 3 (testsAt [3,1,2]) = ⟨3,2,2,4,2,2,2⟩ := by
  rw [← show counts [3,1,2] = insertionSortLineCounts 3 (testsAt [3,1,2]) from line_counts _]
  decide

example : (run [3,1,2]).output = [1,2,3] := by rw [CLRS.Chapter02.InsertionTrace.run_correct]; decide
example : (run [1,1,2]).trace = List.replicate 2 ⟨1,1,0,false⟩ :=
  sorted_trace _ (by decide)
example : (run [3,2,1]).trace = [fullScan 1, fullScan 2] :=
  descending_trace _ (by decide)
example : (run []).trace = [] ∧ (run [1]).trace = [] := by decide

example : (run [3,1,2]).trace.map Event.tests = [2,2] := by decide
example : (run [3,1,2]).trace.map Event.comparisons = [1,2] := by decide
example : (run [3,1,2]).trace.map Event.boundary = [true,false] := by decide
