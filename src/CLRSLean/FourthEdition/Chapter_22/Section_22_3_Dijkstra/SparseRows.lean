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

/-- Traversing each certified row once visits every graph edge exactly once. -/
theorem SparseRows.total {G : WeightedGraph (Fin n)} (rows : SparseRows G) :
    ∑ u : Fin n, (rows.data[u.val]).length = G.edges.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (s := G.edges) (by intro x _; simp)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← List.toFinset_card_of_nodup (rows.nodup u)]
  apply Finset.card_bij (fun v _ => (u,v))
  · intro v hv
    simp [← rows.mem, List.mem_toFinset.mp hv]
  · simp
  · rintro ⟨x,y⟩ h
    simp only [Finset.mem_filter] at h
    have he : x = u := h.2
    subst x; exact ⟨y, by simpa [rows.mem] using h.1, rfl⟩

/-- An upper bound including initialization, edge visits and queue work. -/
def sparseDijkstraBudget (n m : ℕ) := (2 * n + m) * (Nat.clog 2 n + 3)

end CLRS.Chapter24.WeightedGraph
