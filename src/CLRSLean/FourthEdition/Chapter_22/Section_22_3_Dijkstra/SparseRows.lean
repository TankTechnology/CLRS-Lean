import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra

/-!
# Sparse input for shortest paths

Each outgoing row lists its targets once, including any self-loop.
The same vector can be shared by all sources and by any reweighting.
-/

namespace CLRS.Chapter24.WeightedGraph
variable {n : ℕ}

/-- Indexed adjacency lists for a graph with finite vertex identifiers. -/
structure SparseRows (G : WeightedGraph (Fin n)) where
  data : Vector (List (Fin n)) n
  mem : ∀ u v : Fin n, v ∈ data[u.val] ↔ (u,v) ∈ G.edges
  nodup : ∀ u : Fin n, data[u.val].Nodup

/-- An upper bound including initialization, edge visits and queue work. -/
def sparseDijkstraBudget (n m : ℕ) := (2 * n + m) * (Nat.clog 2 n + 3)

end CLRS.Chapter24.WeightedGraph
