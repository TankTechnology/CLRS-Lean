import CLRSLean.FourthEdition.Chapter_19

open CLRS.Chapter21
namespace DisjointDepth
section
open LinkedList LinkedList.WeightedExecution

-- The representative at a FIND position is unaffected by the suffix.
private def initial := State.singleton 4
private def left : List (Operation (Fin 4)) := [.find 0, .union 0 1]
private def both := left ++ [.find 0, .union 2 3, .union 1 3]

example (suffix : List (Operation (Fin 4))) :
    (execute initial (.find 0 :: suffix)).outputs[0]? = some (some 0) ∧
    (execute initial (left ++ .find 0 :: suffix)).outputs[2]? = some (some 1) ∧
    (execute initial (both ++ .find 0 :: suffix)).outputs[5]? = some (some 3) := by
  have h (pre : List (Operation (Fin 4))) :=
    CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_output initial pre suffix 0
  exact ⟨h [], (h left).trans (by native_decide), (h both).trans (by native_decide)⟩

private def pairs : List (Operation (Fin 5)) :=
  [.union 0 1, .find 0, .union 2 3, .union 0 1]

example : let s := State.singleton 5
    let p := (execute s pairs).state.partition
    let q := (execute s (pairs ++ [.union 1 3])).state.partition
    p.sameSet 0 1 ∧ ¬p.sameSet 0 2 ∧ q.sameSet 0 2 ∧ ¬q.sameSet 0 4 := by
  dsimp only
  have base : (State.singleton 5).partition = Partition.discrete := rfl
  simp only [CLRS.Chapter21.LinkedList.WeightedExecution.execute_refines_spec, base]
  simp [pairs, stepSpec_union_sameSet_iff, Partition.discrete_sameSet_iff]
end

section
open CLRS.Chapter21.Analysis

-- This trace has fewer commands than elements, so retain the additive n.
example : (Costed.run (Costed.Machine.initial 8) [.union 0 7]).cost ≤
    81 * inverseAckermann 8 ∧ (Costed.run (Costed.Machine.initial 8) []).cost = 0 :=
  ⟨CLRS.Chapter21.Analysis.Ackermann.run_cost_le_inverseAckermann 8 [.union 0 7], rfl⟩

private def ops : List (Costed.Operation 5) :=
  [.union 0 1, .union 2 3, .union 1 3, .find 0, .union 0 2]

-- Compression and the last redundant union leave node 4 isolated.
example : let p := Forest.partition (Costed.run (Costed.Machine.initial 5) ops).state.forest
    p.sameSet 0 2 ∧ ¬p.sameSet 0 4 := by
  dsimp only
  simp only [CLRS.Chapter21.Analysis.Costed.run_refines_spec]
  simp [ops, Costed.Operation.toSpec, stepSpec_union_sameSet_iff, Partition.discrete_sameSet_iff]

end
end DisjointDepth
