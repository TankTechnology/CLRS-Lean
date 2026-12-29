import CLRSLean.FourthEdition.Chapter_29

namespace CLRS.Chapter29

/-- Maximize x with 0 ≤ x ≤ 1. The dual minimizes y with y ≥ 1. -/
private def unitLP : StandardLP 1 1 := ⟨1, 1, 1⟩

example : unitLP.IsOptimal 1 ∧ unitLP.IsDualOptimal 1 := by
  have hx : unitLP.IsFeasible 1 := by
    simp [StandardLP.IsFeasible, IsNonnegative, unitLP]
  have hy : unitLP.IsDualFeasible 1 := by
    simp [StandardLP.IsDualFeasible, IsNonnegative, unitLP]
  apply (StandardLP.complementarySlackness_iff_optimal unitLP hx hy).mp
  simp [StandardLP.ComplementarySlackness, StandardLP.primalSlack, StandardLP.dualSlack, unitLP]

-- The equations by themselves hold at zero, but the dual vector is infeasible.
example : unitLP.ComplementarySlackness 0 0 ∧ ¬ unitLP.IsDualFeasible 0 := by
  simp [StandardLP.ComplementarySlackness, StandardLP.IsDualFeasible, IsNonnegative, unitLP]

end CLRS.Chapter29
