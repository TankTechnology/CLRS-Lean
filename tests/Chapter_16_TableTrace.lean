import CLRSLean.FourthEdition.Chapter_16

/-! # Growth, shrinking at quarter occupancy and an empty deletion. -/

open CLRS.Chapter17

private def mixed : List TableOp :=
  [.insert, .insert, .insert, .delete, .delete, .delete, .delete]

example : traceCost mixed ⟨0,0⟩ = 10 := by native_decide
example : (execTrace mixed ⟨0,0⟩).size = 0 := by native_decide
example : (execTrace (mixed.take 5) ⟨0,0⟩).size = 2 := by native_decide
example : traceCost mixed ⟨0,0⟩ ≤ 3 * (mixed.length : ℚ) :=
  trace_totalCost_le_three_mul mixed

-- The bound from the empty state cannot simply drop its starting condition.
example : 3 < traceCost [.insert] ⟨4,4⟩ := by native_decide
