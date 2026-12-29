import CLRSLean.FourthEdition.Chapter_35

open CLRS.ApproxVertexCover

-- An empty edge set admits the empty competitor, so the guarantee forces
-- the returned cover to be empty as well.
example (G : CLRS.ApproxVertexCover.Graph Nat Nat) (hloop : ∀ e, G.src e ≠ G.dst e) :
    G.IsVertexCoverOn ∅ (G.approxVertexCover ∅) ∧ G.approxVertexCover ∅ = ∅ := by
  refine ⟨G.approxVertexCover_isVertexCover ∅, ?_⟩
  have h := G.approxVertexCover_two_approx ∅ ∅ (by simp [Graph.IsVertexCoverOn]) hloop
  simpa using h

-- A single endpoint suffices as a comparator for one non-loop edge.
private def singleEdge : CLRS.ApproxVertexCover.Graph (Fin 2) (Fin 1) := ⟨fun _ => 0, fun _ => 1⟩

example : singleEdge.IsVertexCoverOn Finset.univ (singleEdge.approxVertexCover Finset.univ) ∧
    (singleEdge.approxVertexCover Finset.univ).card ≤ 2 := by
  refine ⟨singleEdge.approxVertexCover_isVertexCover _, ?_⟩
  have h := Graph.approxVertexCover_two_approx singleEdge Finset.univ {0}
    (by intro e _; exact Or.inl (by simp [singleEdge])) (by decide)
  simpa using h
