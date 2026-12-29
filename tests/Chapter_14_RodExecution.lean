import CLRSLean.FourthEdition.Chapter_14
open CLRS.Chapter15
#check RodExecution.execute_array
#check RodExecution.execute_candidates
#check RodExecution.execute_entry

#check rodExecution_candidates_le_quadratic
#check RodExecution.execute_writes
example : (RodExecution.execute (fun n => n * n) 4).array = #[0, 1, 4, 9, 16] := by decide
example : (RodExecution.execute (fun _ => 3) 4).array = #[0, 3, 6, 9, 12] := by decide
example : (RodExecution.execute (fun _ => 0) 4).candidates = 10 := by decide
example : (RodExecution.execute (fun _ => 0) 4).writes = 5 := by decide
example : (RodExecution.execute (fun _ => 100) 0).array = #[0] := by decide

-- A constant positive price rewards splitting the rod into unit pieces.
private def price (_ : Nat) := 3
example : bottomUpRodRevenue price 4 = 12 ∧
    (RodExecution.execute price 4).candidates = 10 ∧
    (RodExecution.execute price 4).writes = 5 := by
  rw [← RodExecution.execute_entry price 4 4 le_rfl]
  decide

example : planValue price [4] = 3 ∧ planValue price [1,1,1,1] = 12 ∧
    planValue price (rodCutPlan price 4) = 12 := by
  have h := rodCutPlan_optimal price 4 (other := [1,1,1,1])
    (by simp [PositivePieces]) (by decide)
  refine ⟨by decide, by decide, le_antisymm ?_ h⟩
  rw [(rodCutPlan_correct price 4).2, ← RodExecution.execute_entry price 4 4 le_rfl]
  decide

example : planValue price [] ≤ planValue price (rodCutPlan price 0) :=
  rodCutPlan_optimal price 0 (by simp [PositivePieces]) rfl
