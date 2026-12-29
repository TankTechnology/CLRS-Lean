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

namespace TraversalBoundary

private def diamond : Graph (Fin 5) :=
  ⟨Finset.univ, (fun i => if i = 0 then {1,2} else if i = 1 ∨ i = 2 then {3} else ∅),
    by simp, by simp⟩

private lemma incoming (u : Fin 5) : diamond.Adj u 3 ↔ u = 1 ∨ u = 2 := by
  unfold CLRS.Chapter22.Graph.Adj; fin_cases u <;> decide

-- Neither choice of the layer-one parent is privileged.
example : let r := diamond.bfsStateWithCost 0 (by simp [diamond])
    r.1.distance 3 = some 2 ∧ (r.1.parent 3 = some 1 ∨ r.1.parent 3 = some 2) ∧
    r.1.distance 4 = none ∧ r.2 ≤ 9 := by
  have hs : (0 : Fin 5) ∈ diamond.vertices := by simp [diamond]
  have ok := diamond.bfsState_correct hs
  have path : diamond.ReachableIn 0 3 2 :=
    .tail (.tail (u := 0) (v := 1) .refl (by simp [CLRS.Chapter22.Graph.Adj, diamond])) ((incoming 1).2 (.inl rfl))
  dsimp only
  rw [diamond.bfsStateWithCost_result hs]
  refine ⟨(ok.1 3 2).mpr ⟨path, ?_⟩, ?_, ?_, ?_⟩
  · intro n hp
    cases hp with
    | tail h hlast =>
      have hor := (incoming _).mp hlast
      cases h with
      | refl => simp [Fin.ext_iff] at hor
      | tail => omega
  · obtain ⟨u,hu⟩ := (ok.2.parent_defined_iff 3).mpr ⟨path.reachable diamond, by decide⟩
    rcases (incoming u).mp (ok.2.parent_edge _ _ hu) with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu
  · cases h : (diamond.bfsState 0 hs).distance 4 with
    | none => rfl
    | some n =>
      have hp := ((ok.1 4 n).mp h).1
      cases hp with
      | tail _ last =>
        have no : ∀ u, ¬ diamond.Adj u 4 := by unfold CLRS.Chapter22.Graph.Adj; decide
        exact (no _ last).elim
  · have hw := diamond.bfsStateWithCost_cost_le hs
    have he : diamond.edgeCount = 4 := by
      unfold CLRS.Chapter22.Graph.edgeCount; decide
    rw [he] at hw
    simpa [diamond] using hw

example :
    let G : Graph Unit := ⟨Finset.univ, fun _ => {()}, by simp, by simp⟩
    ∀ k, G.HasDFSEdgeKind k () () ↔ k = .back := by
  intro G k
  have loop : G.Adj () () := by simp [G, CLRS.Chapter22.Graph.Adj]
  have back : G.HasDFSEdgeKind .back () () := G.dfs_self_loop_is_back loop
  exact ⟨fun h => (G.dfs_edge_classification_unique loop).unique h back, by rintro rfl; exact back⟩

end TraversalBoundary
