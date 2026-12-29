import CLRSLean.FourthEdition.Chapter_03.Section_03_3_Standard_Notations_And_Common_Functions.FactorialBounds
import CLRSLean.FourthEdition.Chapter_08.Section_08_1_Lower_Bound_For_Sorting.Execution

/-!
# A finite lower estimate on reachable comparisons

Combine the binary decision-tree bound with the strict Robbins lower
estimate, retaining the linear and half-logarithmic terms.
-/

namespace CLRS.Chapter08

/-- A correct comparison tree has a reachable execution exceeding the
explicit lower estimate at every positive input size. -/
theorem comparisonSort_exists_run_robbins {n : ℕ} (hn : 1 ≤ n) {T : SortTree n}
    (hT : CorrectSort T) :
    ∃ π : Equiv.Perm (Fin n),
      (Chapter03.factorialLogMain n + 1 / (12 * n + 1)) / Real.log 2 <
        ((T.runWithCost π).2 : ℝ) := by
  obtain ⟨π,hπ⟩ := comparisonSort_exists_run_log_factorial hT
  exact ⟨π, (Chapter03.factorial_logb_bounds n hn).1.trans_le hπ⟩

end CLRS.Chapter08
