import CLRSLean.FourthEdition.Chapter_20

open CLRS.Chapter22

-- Inaccessible vertices have no label. Every assigned distance has an
-- actual predecessor chain in the same counted final state.
example {V : Type} [DecidableEq V] (G : Graph V) {s : V} (hs : s ∈ G.vertices) :
    let r := G.bfsStateWithCost s hs
    G.IsCorrectBFSState s r.1 ∧
    (∀ v, (∃ d, r.1.distance v = some d) ↔ G.Reachable s v) ∧
    r.2 ≤ G.vertices.card + G.edgeCount := by
  dsimp only
  rw [G.bfsStateWithCost_result hs]
  exact ⟨G.bfsState_correct hs, fun _ => G.bfsState_distance_defined_iff_reachable hs,
    G.bfsStateWithCost_cost_le hs⟩

example {V : Type} [DecidableEq V] (G : Graph V) {u v : V} (h : G.Adj u v) :
    G.dfsWithCost.1 = G.dfs ∧ G.dfsWithCost.2 = G.vertices.card + G.edgeCount ∧
      ∃! kind, G.HasDFSEdgeKind kind u v :=
  ⟨G.dfsWithCost_result, G.dfsWithCost_cost_eq, G.dfs_edge_classification_unique h⟩
