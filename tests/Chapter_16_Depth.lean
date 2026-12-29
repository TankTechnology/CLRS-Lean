import CLRSLean.FourthEdition.Chapter_16

open CLRS.Chapter17
namespace AmortizedDepth

-- Incurring four flips in one increment consumes the credit of three ones.
private def highCarry := [true,true,true]
example : binaryCounterTraceFlips 1 highCarry +
    trueBitCount (binaryCounterAfter 1 highCarry) ≤ 5 ∧
    binaryCounterTraceFlips 1 highCarry = 4 ∧
    trueBitCount (binaryCounterAfter 1 highCarry) = 1 ∧
    binaryCounterTraceFlips 4 [] = 7 :=
  ⟨CLRS.Chapter17.binaryCounter_trace_potential_le 1 highCarry, by decide⟩

section
open StackExecution
private def ops : List (Command Nat) := [.multiPop 2, .push 4, .pop]
example : (execute [1,2,3] ops).stack.length = 1 ∧
    (execute [1,2,3] [.multiPop 99]).pops = 3 := by
  have h := CLRS.Chapter17.StackExecution.execute_conservation [1,2,3] ops
  have hp : (execute [1,2,3] ops).pops = 3 := by decide
  have hi : (execute [1,2,3] ops).pushes = 1 := by decide
  simp only [hp, hi, List.length_cons, List.length_nil] at h
  exact ⟨by omega, by decide⟩
end

private def empty : ArrayTable Nat := ⟨#[], 0, by decide⟩
private def full : ArrayTable Nat := ⟨#[1,2], 2, by decide⟩

example : (empty.insert 1).toState.size = 1 ∧ (full.insert 3).toState.size = 4 ∧
    ((full.insert 3).insert 4).toState.size = 4 ∧
    ((full.insert 3).insert 4).elements = #[1,2,3,4] := by
  simp only [CLRS.Chapter17.arrayTable_toState_insert]
  decide

-- The rule includes equality at the quarter-full threshold but the
-- half-load conclusion needs a positive surviving population.
example : loadFactor (sharpDelete ⟨3,8⟩) = 1/2 ∧ (sharpDelete ⟨3,8⟩).num = 2 ∧
    (sharpDelete ⟨3,8⟩).size = 4 ∧ (sharpDelete ⟨4,8⟩).size = 8 ∧
    loadFactor (sharpDelete ⟨1,8⟩) ≠ 1/2 :=
  ⟨CLRS.Chapter17.sharpDelete_loadFactor_eq_half_of_contract _ (by decide) (by decide), by native_decide⟩

end AmortizedDepth
