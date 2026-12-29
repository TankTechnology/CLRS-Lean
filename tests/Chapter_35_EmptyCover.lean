import CLRSLean.FourthEdition.Chapter_35

open CLRS.ApproxVertexCover

-- An empty edge set admits the empty competitor, so the guarantee forces
-- the returned cover to be empty as well.
example (G : CLRS.ApproxVertexCover.Graph Nat Nat) (hloop : ∀ e, G.src e ≠ G.dst e) :
    G.IsVertexCoverOn ∅ (G.approxVertexCover ∅) ∧ G.approxVertexCover ∅ = ∅ := by
  refine ⟨G.approxVertexCover_isVertexCover ∅, ?_⟩
  have h := G.approxVertexCover_two_approx ∅ ∅ (by simp [Graph.IsVertexCoverOn]) hloop
  simpa using h
