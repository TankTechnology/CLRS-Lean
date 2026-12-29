import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra.Sparse

open CLRS.Chapter24 WeightedGraph

namespace SparseDijkstraTests
def g : WeightedGraph (Fin 3) where
  edges := {(0,0), (0,1)}
  w := fun _ _ => 0

def rows : g.SparseRows where
  data := #v[[1,0], [], []]
  mem := by decide
  nodup := by decide

private theorem nonneg : g.Nonneg := by simp [Nonneg, g]

example : (g.sparseDijkstra rows 0).1 0 = 0 :=
  g.isShortestDist_self_zero nonneg _ _ (g.sparseDijkstra_correct rows nonneg 0)

example : (g.sparseDijkstra rows 0).1 1 = 0 := by
  have h := g.sparseDijkstra_correct rows nonneg 0 1
  apply le_antisymm
  · simpa [g, walkWeight] using h.1 [0,1] ⟨by simp [g, Adj], rfl, rfl⟩
  · rcases h.2 with he | ⟨p,hp,he⟩
    · rw [he]; exact le_top
    · rw [← he]; exact_mod_cast g.walkWeight_nonneg nonneg hp.chain

example : (g.sparseDijkstra rows 1).1 0 = ⊤ := by
  rcases (g.sparseDijkstra_correct rows nonneg 1 0).2 with he | ⟨p,hp,_⟩
  · exact he
  cases p with
  | nil => simpa using hp.head
  | cons x xs =>
    have hx : x = 1 := by simpa using hp.head
    subst x
    cases xs with
    | nil => simpa using hp.last
    | cons y ys =>
      have h : g.Adj 1 y := hp.chain.rel_head
      simp [g, Adj] at h

example : (g.sparseDijkstra rows 0).2 ≤ 40 := by
  exact (g.sparseDijkstra_cost_le rows 0).trans (by decide)

end SparseDijkstraTests

namespace TiedDijkstraTests

def graph : WeightedGraph (Fin 4) where
  edges := {(0,1), (0,2), (1,2), (2,1)}
  w _ _ := 0

def rows : graph.SparseRows where
  data := #v[[2,1], [2], [1], []]
  mem := by decide
  nodup := by decide

example (v : Fin 4) (hv : v = 1 ∨ v = 2) : (graph.sparseDijkstra rows 0).1 v = 0 := by
  have hnn : graph.Nonneg := by simp [Nonneg, graph]
  have h := graph.sparseDijkstra_correct rows hnn 0 v
  apply le_antisymm
  · have he : graph.Adj 0 v := by rcases hv with rfl | rfl <;> decide
    simpa [graph, walkWeight] using h.1 [0,v] ⟨by simp [he], rfl, rfl⟩
  · rcases h.2 with he | ⟨p,hp,he⟩
    · rw [he]; exact le_top
    · rw [← he]; exact_mod_cast graph.walkWeight_nonneg hnn hp.chain

end TiedDijkstraTests
