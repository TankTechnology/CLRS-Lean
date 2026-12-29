import CLRSLean.FourthEdition.Chapter_14

open CLRS.Chapter15
namespace DPDepth

private def price (_ : Nat) := 3
private def initial (n : Nat) := if n = 2 then some 6 else none

-- A cached subproblem and a second query against the returned cache.
example : let first := memoizedRodCut price 4 initial
    first.1 = 12 ∧ (memoizedRodCut price 4 first.2).1 = 12 ∧ ConsistentCache price first.2 := by
  have h : ConsistentCache price initial := by
    intro k v h
    by_cases hk : k = 2
    · subst k
      have hv := Option.some.inj (show some 6 = some v from h)
      subst v
      native_decide
    · simp [initial, hk] at h
  have h1 := CLRS.Chapter15.memoizedRodCut_correct price 4 initial h
  have h2 := memoizedRodCut_correct price 4 _ h1.2
  have value : bottomUpRodRevenue price 4 = 12 := by native_decide
  exact ⟨h1.1.trans value, h2.1.trans value, h1.2⟩

example : (memoizedRodCut price 4 (fun _ => some 99)).1 ≠ bottomUpRodRevenue price 4 := by
  native_decide

-- Dimensions affect the objective, but leave the number of split trials unchanged.
private def dims (i : Nat) := ([30,35,15,5,10,20,25][i]?).getD 1
example : (MatrixChainExecution.execute dims 5).candidateVisits = 35 ∧
    (MatrixChainExecution.execute (fun _ => 1) 5).candidateVisits = 35 ∧
    (MatrixChainExecution.execute dims 0).candidateVisits = 0 := by
  have h := CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits_closed dims 5
  have h' := MatrixChainExecution.execute_candidateVisits_closed (fun _ => 1) 5
  have h0 := MatrixChainExecution.execute_candidateVisits_closed dims 0
  omega

private def width : Nat → Nat | 0 => 1 | 1 => 0 | _ => 2
private def step (_ : Nat) (_ : Array (Array Nat)) (_ : Nat) := (9, 0)

example : let states := (DPExecution.buildLayers width step 3).evaluatedStates
    states.Nodup ∧ states = [(2,1), (2,0), (0,0)] :=
  ⟨CLRS.Chapter15.DPExecution.buildLayers_evaluatedStates_nodup width step 3, by decide⟩

private def p (_ : Nat) := 2
private def q (i : Nat) := if i = 0 then 3 else 5

-- One key with two dummy leaves. The offset-one empty cell has its own cost.
example : let rows := (OBST.Execution.execute p q 1).rows
    (DPExecution.get rows 1 0).root = 1 ∧ (DPExecution.get rows 1 0).weight = 10 ∧
    (DPExecution.get rows 1 0).cost = 18 ∧ (DPExecution.get rows 0 1).cost = 5 := by
  have h := CLRS.Chapter15.OBST.Execution.execute_get_correct p q 1 1 0 (by decide) (by decide)
  have h0 := OBST.Execution.execute_get_correct p q 1 0 1 (by decide) (by decide)
  obtain ⟨hl, hr, _⟩ := h.2.2 (by decide)
  exact ⟨Nat.le_antisymm hr hl, h.2.1.trans (by native_decide), h.1.trans (by native_decide),
    h0.1.trans (by native_decide)⟩

end DPDepth
