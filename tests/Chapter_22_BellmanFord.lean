import CLRSLean.FourthEdition.Chapter_22
open CLRS.Chapter24 WeightedGraph

#check WeightedGraph.bellmanFordWithCost_edgeVisits
#check WeightedGraph.bellmanFord_eq_none_iff
#check WeightedGraph.bellmanFord_eq_some_iff
#check WeightedGraph.bellmanFord_eq_none_iff_of_reaches_all
#check WeightedGraph.bellmanFord_success_spec

namespace BellmanFordRegression

/-- Changing the source changes the result, even though the graph has a
negative cycle in both cases. -/
def isolated : WeightedGraph (Fin 2) where
  edges := {(1,1)}
  w := fun _ _ => -1

theorem onlyZero {v : Fin 2} {p : List (Fin 2)}
    (h : isolated.IsWalkFrom 0 v p) : p = [0] ∧ v = 0 := by
  cases p with
  | nil => simpa using h.head
  | cons x t =>
    have hx : x = 0 := by simpa using h.head
    subst x
    cases t with
    | nil =>
      have hv : (0 : Fin 2) = v := by simpa using h.last
      exact ⟨rfl, hv.symm⟩
    | cons y ys =>
      have e : isolated.Adj 0 y := h.chain.rel_head
      simp [Adj, isolated] at e

example : isolated.bellmanFord 1 = none := by
  apply (isolated.bellmanFord_eq_none_iff _).mpr
  exact ⟨1, [1], [1,1], ⟨by simp, rfl, rfl⟩, ⟨by simp [Adj, isolated], rfl, rfl⟩,
    by norm_num [isolated]⟩

theorem succeedsAtZero : isolated.bellmanFord 0 = some (isolated.shortestDist 0) := by
  refine (isolated.bellmanFord_eq_some_iff _ _).mpr ⟨?_,rfl⟩
  rintro ⟨x,p,q,hp,hq,hn⟩
  obtain ⟨_, rfl⟩ := onlyZero hp
  rw [(onlyZero hq).1] at hn
  simp at hn

example : ∃ paths, isolated.bellmanFordPaths 0 = some paths ∧
    paths 0 = some [0] ∧ paths 1 = none := by
  obtain ⟨paths, h, spec⟩ := isolated.bellmanFordPaths_spec succeedsAtZero
  refine ⟨paths,h,?_,?_⟩
  · cases heq : paths 0 with
    | none =>
      have hn := (isolated.bellmanFord_success_spec succeedsAtZero 0).2.1.mp ((spec 0).1.mp heq)
      exact (hn ⟨[0], ⟨by simp, rfl, rfl⟩⟩).elim
    | some p => rw [(onlyZero ((spec 0).2 p heq).1).1]
  · apply (spec 1).1.mpr
    apply (isolated.bellmanFord_success_spec succeedsAtZero 1).2.1.mpr
    rintro ⟨p,hp⟩
    have := (onlyZero hp).2
    contradiction

example (s : Fin 2) : (isolated.bellmanFordWithCost s).2 = 2 := by
  rw [bellmanFordWithCost_edgeVisits]
  simp [isolated]

/-- Failure can be caused by a cycle strictly downstream of the source. -/
def downstream : WeightedGraph (Fin 3) where
  edges := {(0,1), (1,2), (2,1)}
  w := fun u v => if u = 2 ∧ v = 1 then -2 else 1

example : downstream.bellmanFord 0 = none := by
  apply (downstream.bellmanFord_eq_none_iff _).mpr
  refine ⟨1,[0,1],[1,2,1], ⟨?_, rfl, rfl⟩, ⟨?_, rfl, rfl⟩, ?_⟩ <;>
    norm_num [Adj, downstream, show (1 : Fin 3) ≠ 2 by decide]

end BellmanFordRegression
