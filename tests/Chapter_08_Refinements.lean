import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_08

open CLRS.Chapter08 CLRS.Probability

#assert_axioms CLRS.Chapter03.factorial_log_bounds
#assert_axioms CLRS.Chapter03.factorial_logb_bounds
#assert_axioms comparisonSort_exists_run_robbins
#assert_axioms collisionFamily_work_le
#assert_axioms collisionFamily_square_work_le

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

example : ∃ π, (CLRS.Chapter03.factorialLogMain 2 + 1 / 25) / Real.log 2 <
    ((pairTree.runWithCost π).2 : ℝ) := by
  have h := comparisonSort_exists_run_robbins (by decide) pairCorrect
  norm_num at h
  exact h

-- Choosing an identity or swap permutation by one shared bit makes the
-- buckets perfectly dependent, yet the two keys can never collide.
private def coupled (b : Bool) (i : Fin 2) : Fin 2 := if b then i else Fin.rev i

private theorem coupled_bound : CollisionBound coupled := by
  intro i j hij
  have hne (s : Bool) : coupled s i ≠ coupled s j := by
    cases s <;> simp [coupled, hij]
  simp [fintypeExpect, indicator, hne]

example (rank : Bool → Fin 2 → Nat) :
    fintypeExpect (fun b => ((bucketSortByRankWithCost 2 (fun i => (coupled b i : Nat))
      (rank b) (List.finRange 2)).2 : ℝ)) ≤ 24 := by
  convert collisionFamily_square_work_le (by decide) coupled coupled_bound rank using 1
  norm_num

-- With a single bucket all pairs collide and the quadratic term matters.
example (rank : Unit → Fin 3 → Nat) :
    fintypeExpect (fun s => ((bucketSortByRankWithCost 1 (fun _ => 0)
      (rank s) (List.finRange 3)).2 : ℝ)) ≤ 38 := by
  let assign : Unit → Fin 3 → Fin 1 := fun _ _ => 0
  have hb : CollisionBound assign := by
    intro i j _
    simp [assign, indicator, fintypeExpect]
  have h := collisionFamily_work_le (by decide) assign hb rank
  norm_num [assign] at h
  exact h

example (rank : Unit → Fin 0 → Nat) :
    fintypeExpect (fun s => ((bucketSortByRankWithCost 3 (fun _ => 0)
      (rank s) (List.finRange 0)).2 : ℝ)) ≤ 6 := by
  let assign : Unit → Fin 0 → Fin 3 := fun _ _ => 0
  have hb : CollisionBound assign := fun i => Fin.elim0 i
  have h := collisionFamily_work_le (by decide) assign hb rank
  norm_num [assign] at h
  exact h
