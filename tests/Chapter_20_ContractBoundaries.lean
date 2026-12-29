import CLRSLean.FourthEdition.Chapter_20

open CLRS.Chapter22

example :
    let G : Graph Unit := ⟨Finset.univ, fun _ => {()}, by simp, by simp⟩
    ¬G.IsDAG := by
  intro G h
  exact (G.isDAG_iff_no_cycle.mp h)
    ⟨[()], (), (), (G.isCycle_singleton_iff ()).mpr (by simp [G, CLRS.Chapter22.Graph.Adj])⟩

-- A disconnected graph still pays for every vertex, even with no outgoing rows.
example (n : ℕ) :
    let G : Graph (Fin n) := ⟨Finset.univ, fun _ => ∅, by simp, by simp⟩
    G.finishOrderWithCost.2 = 2 * n ∧
    G.kosarajuComponentsWithFilterCost.2 = n * G.kosarajuComponents.length ∧
    G.kosarajuLinear.2 = 5 * n := by
  intro G
  rw [G.finishOrderWithCost_spec.2.2, G.kosarajuComponentsWithFilterCost_cost_eq,
    G.kosarajuLinear_cost_eq]
  simp [G, Graph.edgeCount]

-- A complete pair of vertices forms a nontrivial strongly connected graph.
example :
    let G : Graph (Fin 2) := ⟨Finset.univ, fun _ => Finset.univ, by simp, by simp⟩
    G.IsSCCPartition G.kosarajuLinear.1 ∧ G.kosarajuLinear.2 = 22 := by
  intro G
  refine ⟨G.kosarajuLinear_isSCCPartition, ?_⟩
  rw [G.kosarajuLinear_cost_eq]
  simp [G, Graph.edgeCount]
