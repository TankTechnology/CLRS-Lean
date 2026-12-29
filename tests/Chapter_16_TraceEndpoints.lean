import CLRSLean.FourthEdition.Chapter_16.Section_16_1_Amortized_Framework

/-! # Endpoint conditions required when replacing actual by charged costs. -/
open CLRS.Chapter17

-- A unit of initial credit covers work beyond the charged amount.
private def paid : AccountingTrace := ⟨fun _ => 2, fun _ => 1, fun i => 1 - (i : Int)⟩

example : Int.ofNat (prefixCost paid.actual 1) ≤ Int.ofNat (prefixCost paid.charge 1) + 1 :=
  accounting_totalCost_le_totalCharge paid 1 1 rfl (by
    intro i hi
    interval_cases i
    decide) (by decide)
example : prefixCost paid.actual 1 > prefixCost paid.charge 1 := by decide

-- A decreasing potential invalidates an unconditional amortized upper bound.
private def spent : PotentialTrace := ⟨fun _ => 3, fun i => 1 - (i : Int)⟩
example : prefixCostR spent.actual 1 > prefixCostR (amortizedCost spent) 1 := by decide
example : prefixCostR spent.actual 1 = prefixCostR (amortizedCost spent) 1 + 1 := by
  rw [potential_totalCost_eq_totalAmortized_sub_delta]
  decide

private def saved : PotentialTrace := ⟨fun _ => 3, fun i => (i : Int)⟩
example : prefixCostR saved.actual 2 ≤ prefixCostR (amortizedCost saved) 2 :=
  potential_totalCost_le_totalAmortized saved 2 (by decide)
