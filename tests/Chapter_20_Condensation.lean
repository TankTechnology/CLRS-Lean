import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.Condensation

open CLRS.Chapter22 Graph Finset

#assert_axioms CLRS.Chapter22.Graph.componentId_eq_iff
#assert_axioms CLRS.Chapter22.Graph.condensation_adj_iff
#assert_axioms CLRS.Chapter22.Graph.condensation_edge
#assert_axioms CLRS.Chapter22.Graph.condensation_isDAG
#assert_axioms CLRS.Chapter22.Graph.condensationOrder_topological

-- Two cycles, two distinct edges between them, and an isolated vertex.
private def g : Graph (Fin 5) :=
  ⟨univ, ![{1,2},{0,3},{3},{2},∅], by simp, by simp⟩

private theorem compEq {i j : Fin 5} (h : g.Adj i j) (h' : g.Adj j i) :
    g.componentId i = g.componentId j :=
  (g.componentId_eq_iff (mem_univ _) (mem_univ _)).mpr
    ⟨g.reachable_adj h, g.reachable_adj h'⟩

private theorem id01 : g.componentId 0 = g.componentId 1 :=
  compEq (by unfold CLRS.Chapter22.Graph.Adj; decide) (by unfold CLRS.Chapter22.Graph.Adj; decide)

private theorem id23 : g.componentId 2 = g.componentId 3 :=
  compEq (by unfold CLRS.Chapter22.Graph.Adj; decide) (by unfold CLRS.Chapter22.Graph.Adj; decide)

private theorem crossing : g.condensation.Adj (g.componentId 0) (g.componentId 2) := by
  apply (g.condensation_edge (u := 0) (v := 2) (by unfold CLRS.Chapter22.Graph.Adj; decide)).mpr
  intro h
  have stay (v : Fin 5) (hr : g.Reachable 2 v) : v ∈ ({2,3} : Finset (Fin 5)) := by
    induction hr with
    | refl => decide
    | @tail x y _ he ih =>
      have closed : ∀ i ∈ ({2,3} : Finset (Fin 5)), g.adj i ⊆ ({2,3} : Finset (Fin 5)) := by
        decide
      exact closed x ih he
  exact (show (0 : Fin 5) ∉ ({2,3} : Finset (Fin 5)) by decide) (stay 0 h.2)

example : g.condensation.Adj (g.componentId 1) (g.componentId 3) ∧
    ¬g.condensation.Adj (g.componentId 0) (g.componentId 1) ∧
    g.condensationOrder.idxOf (g.componentId 0) <
      g.condensationOrder.idxOf (g.componentId 2) := by
  rw [← id01, ← id23]
  exact ⟨crossing, fun h => (g.condensation_adj_iff _ _ |>.mp h).2.2.1 rfl,
    g.condensationOrder_topological.2.2 _ (g.condensation.adj_mem_left crossing) _ crossing⟩

example : g.componentId 4 = {4} ∧ g.componentId 4 ∈ g.condensationOrder := by
  obtain ⟨hc, h4⟩ := g.componentId_spec (v := 4) (mem_univ _)
  refine ⟨?_, (g.condensationOrder_topological.2.1 _).mpr (List.mem_toFinset.mpr hc)⟩
  ext i
  rw [mem_singleton]
  constructor
  · intro hi
    have hr := (g.kosarajuLinear_isSCCPartition.2.2.1 _ hc 4 h4 i hi).1
    clear hi
    induction hr with
    | refl => rfl
    | tail _ he ih =>
      subst_vars
      simp [CLRS.Chapter22.Graph.Adj, g] at he
  · rintro rfl
    exact h4
