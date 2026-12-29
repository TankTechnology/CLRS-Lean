import CLRSLean.FourthEdition.Chapter_35.Section_35_4_Randomization_And_Linear_Programming.VertexCoverLP
import CLRSLean.Audit.Axioms

open CLRS.RandomizedLP CLRS.RandomizedLP.VertexCoverLP Finset
noncomputable section

private def edge : CLRS.ApproxVertexCover.Graph (Fin 2) (Fin 1) := ⟨fun _ => 0,fun _ => 1⟩
private def unitWeight : Fin 2 → ℚ := fun _ => 1

-- Edge constraints reject the zero vector and accept an endpoint indicator.
example : ¬ (program edge univ unitWeight).IsFeasible (fun _ => 0) := by
  rw [feasible_iff]
  norm_num [edge]
example : (program edge univ unitWeight).IsFeasible (fun v => if v=0 then 1 else 0) := by
  rw [feasible_iff]
  norm_num [edge]

-- The feasibility and weight guarantees concern the same solver output.
example : let result := execute edge univ unitWeight (by intro; norm_num [unitWeight])
    edge.IsVertexCoverOn univ result ∧ vertexWeight unitWeight result ≤ 2 := by
  have h := VertexCoverLP.execute_correct edge univ unitWeight (by intro; norm_num [unitWeight]) {0}
    (by intro e _; exact Or.inl (by simp [edge]))
  simpa [vertexWeight,unitWeight] using h

-- A self-loop contributes both incidences: its LP optimum can be 1/2.
private def loop : CLRS.ApproxVertexCover.Graph (Fin 1) (Fin 1) := ⟨id,id⟩
example : (program loop univ (fun _ => 1)).IsFeasible (fun _ => (1:ℝ)/2) := by
  rw [feasible_iff]
  norm_num [loop]
-- Even a zero-weight loop requires its unique endpoint in the returned cover.
example : let result := execute loop univ (fun _ => 0) (by simp)
    (0 : Fin 1) ∈ result ∧ vertexWeight (fun _ => 0) result = 0 := by
  have h := VertexCoverLP.execute_correct loop univ (fun _ => 0) (by simp) {0}
    (by intro e _; exact Or.inl (mem_singleton.mpr (Subsingleton.elim _ _)))
  refine ⟨by simpa [loop] using h.1 0 (mem_univ _), le_antisymm ?_ ?_⟩
  · simpa only [vertexWeight, sum_singleton, mul_zero] using h.2
  · exact sum_nonneg (by simp)

-- With no active edges, the optimum and returned weight are zero.
example : vertexWeight unitWeight (execute edge ∅ unitWeight (by intro; norm_num [unitWeight])) = 0 := by
  have h := execute_two_approx edge ∅ unitWeight (by intro; norm_num [unitWeight]) ∅ (by simp [CLRS.ApproxVertexCover.Graph.IsVertexCoverOn])
  have hn : 0 ≤ vertexWeight unitWeight (execute edge ∅ unitWeight (by intro; norm_num [unitWeight])) := by
    unfold vertexWeight
    exact sum_nonneg (by intro v _; norm_num [unitWeight])
  simp only [vertexWeight, sum_empty, mul_zero] at h
  exact le_antisymm h hn

#assert_axioms feasible_iff
#assert_axioms solve_weight_le
#assert_axioms execute_correct

-- The empty carrier also has a total solver-to-cover interface.
example : execute (⟨Fin.elim0,Fin.elim0⟩ : CLRS.ApproxVertexCover.Graph (Fin 0) (Fin 0))
    ∅ (fun _ => 0) (by simp) = ∅ := by
  ext v
  exact Fin.elim0 v

-- Three distinct literals can involve only two variables. Such a clause
-- lies outside the uniform 7/8 expectation theorem.
example : ¬ Is3CNFClause ({(0, true), (0, false), (1, true)} : Finset (Literal 2)) := by
  intro h
  exact h.2 (l₁ := (0, true)) (l₂ := (0, false))
    (by decide) (by decide) (by decide) rfl

open CLRS.Probability

private def formula : Finset (Finset (Literal 3)) := {{(0, true), (1, false), (2, true)}}
private theorem valid : ∀ c ∈ formula, Is3CNFClause c := by
  intro c hc
  obtain rfl := mem_singleton.mp hc
  unfold Is3CNFClause
  decide

-- The all-true comparator satisfies the only clause, so the guarantee is tight.
example : (7 : ℝ) / 8 ≤ fintypeExpect (fun σ : Assignment 3 =>
    ∑ c ∈ formula, indicator (ClauseSatisfied c σ)) := by
  have h := max3cnf_approx formula valid (fun _ => true)
  rw [show satisfiedCount formula (fun _ => true) = 1 by decide] at h
  simpa using h

example : fintypeExpect (fun σ : Assignment 3 =>
    ∑ c ∈ formula, indicator (ClauseSatisfied c σ)) = (7 : ℝ) / 8 := by
  simpa [formula] using max3cnf_expect_satisfied formula valid

example : fintypeExpect (fun σ : Assignment 3 =>
    ∑ c ∈ (∅ : Finset (Finset (Literal 3))), indicator (ClauseSatisfied c σ)) = 0 := by
  rw [max3cnf_expect_satisfied _ (by simp)]
  simp
