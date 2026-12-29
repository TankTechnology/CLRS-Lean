import CLRSLean.FourthEdition.Chapter_19
import CLRSLean.Audit.Axioms
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.find_output
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.execute_erase
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.execute_bound

open CLRS.Chapter21 CLRS.Chapter21.Analysis CLRS.Chapter21.Analysis.Costed
open CLRS.Chapter21.Analysis.Costed.Observed

private def pre : List (Costed.Operation 4) := [.find 0, .union 0 1]
private def ops : List (Costed.Operation 4) :=
  pre ++ [.find 0, .union 2 3, .union 1 3, .find 0]

-- Later merges change the root of element 0 from 0 to 1 and then 3.
example : (execute (Machine.initial 4) ops).outputs =
    [some 0, none, some 1, none, none, some 3] := by native_decide

example (rest : List (Costed.Operation 4)) :
    (execute (Machine.initial 4) (pre ++ .find 0 :: rest)).outputs[2]? = some (some 1) ∧
    (Forest.partition (run (Machine.initial 4) pre).state.forest).sameSet 0 1 := by
  have h := CLRS.Chapter21.Analysis.Costed.Observed.find_output (Machine.initial 4) pre rest 0
  have e : (run (Machine.initial 4) pre).state.forest.rootD 0 = 1 := by native_decide
  dsimp only at h
  rw [show (run (Machine.initial 4) pre).state.forest.rootD (↑(0 : Fin 4)) = 1 from e] at h
  exact h

example : (execute (Machine.initial 4) ops).result = run (Machine.initial 4) ops ∧
    (execute (Machine.initial 4) ops).result.cost ≤ 90 * inverseAckermann 4 :=
  ⟨execute_erase _ _, CLRS.Chapter21.Analysis.Costed.Observed.execute_bound ops⟩

example : (execute (Machine.initial 0) []).outputs = [] := rfl
