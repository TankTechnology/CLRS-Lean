import CLRSLean.FourthEdition.Chapter_08
open CLRS.Chapter08
#check SortTree.runWithCost_result
#check comparisonSort_exists_run_lowerBound

-- A self-comparison makes the deeper right subtree unreachable.
private def unreachableTree : SortTree 1 :=
  .node 0 0 (.leaf 1) (.node 0 0 (.leaf 1) (.node 0 0 (.leaf 1) (.leaf 1)))

example : unreachableTree.height = 3 := by decide
example (π : Equiv.Perm (Fin 1)) : (unreachableTree.runWithCost π).2 = 1 := by
  simp [unreachableTree, SortTree.runWithCost]

example : CorrectSort unreachableTree := by
  intro π
  simp only [unreachableTree, SortTree.run, le_refl, if_true]
  congr 1
  exact Subsingleton.elim _ _

-- No reachability assumptions on all syntactic branches are necessary.
example (n : Nat) (hn : 2 ≤ n) (T : SortTree n) (hT : CorrectSort T) :
    ∃ π, ((n : ℝ) / 2) * Real.logb 2 (n : ℝ) ≤ ((T.runWithCost π).2 : ℝ) :=
  comparisonSort_exists_run_lowerBound n hn hT

-- The factorial interface also handles the empty permutation type's single input.
example (T : SortTree 0) (hT : CorrectSort T) :
    ∃ π, Real.logb 2 ((0 : Nat).factorial : ℝ) ≤ ((T.runWithCost π).2 : ℝ) :=
  comparisonSort_exists_run_log_factorial hT

private def pairTree : SortTree 2 :=
  .node 0 1 (.leaf 1) (.leaf (Equiv.swap 0 1))

-- The sole comparison suffices for every permutation of two distinct keys.
private theorem pairCorrect : CorrectSort pairTree := by
  intro π
  have hne := π.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hcases : π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0 := by omega
  rcases hcases with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have h : π = 1 := by ext i; fin_cases i <;> simp [h0, h1]
    simp [pairTree, SortTree.run, h]
  · have h : π = Equiv.swap 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
    simp [pairTree, SortTree.run, h]

example : ∃ π, 1 ≤ (pairTree.runWithCost π).2 := by
  have h := comparisonSort_exists_run_lowerBound 2 (by decide) pairCorrect
  norm_num [Real.logb, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at h
  exact h
