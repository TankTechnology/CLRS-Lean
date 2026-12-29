import Mathlib

/-! # Section 20.1 - Representing Graphs

This section defines the finite-graph model used by the Chapter 20 algorithm
track.  A graph is a finite vertex set together with an adjacency function.
Undirected graphs are obtained by requiring symmetric adjacency.

The main concepts are:

- {lit}`Graph V`: a directed graph on vertex type {lit}`V`.
- {lit}`Graph.Adj u v`: there is a directed edge from {lit}`u` to {lit}`v`.
- {lit}`Graph.IsWalk p`: {lit}`p` is a non-empty list of vertices where each
  consecutive pair is an edge.
- {lit}`Graph.IsPath p`: a walk with no repeated vertices.
- {lit}`Graph.IsCycle p u v`: a path from {lit}`u` to {lit}`v` closed by
  the edge {lit}`v → u`. A singleton path represents a self-loop.
- {lit}`Graph.Reachable u v`: the reflexive-transitive closure of adjacency.
- {lit}`Graph.ConnectedComponent u`: the set of vertices reachable from
  {lit}`u`.

For a start vertex in the graph, {lit}`Graph.exists_isPath_of_reachable`
extracts a simple path from a reachability proof. In the other direction,
{lit}`Graph.reachable_of_isWalkFromTo` turns any walk into reachability.
Closing a path by one edge gives the cycle characterization
{lit}`Graph.transGen_self_iff_exists_cycle`.
-/

namespace CLRS
namespace Chapter22

/-- A finite directed graph: a vertex set plus an adjacency function.

We require adjacency to be empty outside the vertex set, so every edge has both
endpoints in {lit}`vertices`. -/
structure Graph (V : Type) [DecidableEq V] where
  vertices : Finset V
  adj : V → Finset V
  adj_sub : ∀ v ∈ vertices, adj v ⊆ vertices
  adj_outside : ∀ v ∉ vertices, adj v = ∅

namespace Graph

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Directed adjacency: {lit}`v` is a neighbor of {lit}`u`. -/
def Adj (u v : V) : Prop := v ∈ G.adj u

/-- If {lit}`u` is adjacent to {lit}`v`, then {lit}`u` is a vertex of the graph. -/
theorem adj_mem_left {u v : V} (hadj : G.Adj u v) : u ∈ G.vertices := by
  by_contra h
  have : G.adj u = ∅ := G.adj_outside u h
  simp [Adj, this] at hadj

/-- If {lit}`u` is adjacent to {lit}`v`, then {lit}`v` is a vertex of the graph. -/
theorem adj_mem_right {u v : V} (hadj : G.Adj u v) : v ∈ G.vertices := by
  have hu := G.adj_mem_left hadj
  exact G.adj_sub u hu hadj

/-- A walk is a non-empty vertex list where each consecutive pair is an edge. -/
def IsWalk (p : List V) : Prop :=
  p ≠ [] ∧ (∀ v ∈ p, v ∈ G.vertices) ∧ List.IsChain (fun x y => y ∈ G.adj x) p

/-- {lit}`p` is a walk from {lit}`u` to {lit}`v`. -/
def IsWalkFromTo (p : List V) (u v : V) : Prop :=
  G.IsWalk p ∧ p.head? = some u ∧ p.getLast? = some v

/-- A path is a walk with no repeated vertices. -/
def IsPath (p : List V) : Prop :=
  G.IsWalk p ∧ p.Nodup

/-- A directed cycle stores each vertex once. The closing edge from {lit}`v`
to {lit}`u` supplies at least one edge even when the path is {lit}`[u]`. -/
def IsCycle (p : List V) (u v : V) : Prop :=
  G.IsPath p ∧ p.head? = some u ∧ p.getLast? = some v ∧ G.Adj v u

/-- Reachability: reflexive-transitive closure of the adjacency relation. -/
def Reachable (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- The connected component of {lit}`u` is the set of vertices reachable from {lit}`u`.

It is a {name}`Set` rather than a {name}`Finset` because the decidable
characterisation of reachability will come from an explicit graph-search
algorithm in later sections. -/
def ConnectedComponent (u : V) : Set V :=
  { v | v ∈ G.vertices ∧ G.Reachable u v }

-- Basic facts about walks.

/-- A graph vertex by itself forms a walk. -/
theorem isWalk_singleton {u : V} (hu : u ∈ G.vertices) : G.IsWalk [u] := by
  constructor
  · simp
  constructor
  · intro v hv
    simp at hv
    rwa [hv]
  · simp

/-- A one-vertex path forms a cycle exactly when its vertex has a self-loop. -/
theorem isCycle_singleton_iff (u : V) : G.IsCycle [u] u u ↔ G.Adj u u :=
  ⟨fun h => h.2.2.2, fun h =>
    ⟨⟨G.isWalk_singleton (G.adj_mem_left h), by simp⟩, rfl, rfl, h⟩⟩

/-- Adjacency implies a two-vertex walk. -/
theorem isWalk_pair {u v : V} (hu : u ∈ G.vertices) (hadj : G.Adj u v) :
    G.IsWalk [u, v] := by
  have hv : v ∈ G.vertices := G.adj_sub u hu hadj
  constructor
  · simp
  constructor
  · intro a ha
    simp at ha
    cases ha with
    | inl h => rwa [h]
    | inr h => rwa [h]
  · simp [Adj] at hadj ⊢
    exact hadj

-- Reachability is a preorder on vertices.

/-- Reachability is reflexive. -/
theorem reachable_refl (u : V) : G.Reachable u u :=
  Relation.ReflTransGen.refl

/-- Reachability is transitive. -/
theorem reachable_trans {u v w : V}
    (huv : G.Reachable u v) (hvw : G.Reachable v w) : G.Reachable u w :=
  Relation.ReflTransGen.trans huv hvw

/-- An edge implies reachability in one step. -/
theorem reachable_adj {u v : V} (hadj : G.Adj u v) : G.Reachable u v :=
  Relation.ReflTransGen.tail Relation.ReflTransGen.refl hadj

/-- Every vertex reachable from a vertex of the graph is again a vertex of the
graph. -/
theorem reachable_mem_vertices {u v : V} (hu : u ∈ G.vertices) (h : G.Reachable u v) :
    v ∈ G.vertices := by
  induction h with
  | refl => exact hu
  | tail _ hadj _ih => exact G.adj_mem_right hadj

/-- Following the edges of a walk proves reachability of its last vertex. -/
theorem reachable_of_isWalkFromTo {p : List V} {u v : V}
    (h : G.IsWalkFromTo p u v) : G.Reachable u v := by
  obtain ⟨⟨hne, _, hchain⟩, hhead, hlast⟩ := h
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
  rw [← hhead, ← hlast]
  exact List.relationReflTransGen_of_exists_isChain p hchain hne

/-- Reachability from a graph vertex admits a simple path. When the next
vertex already occurs on the path, keep the prefix ending at that vertex. -/
theorem exists_isPath_of_reachable {u v : V} (hu : u ∈ G.vertices)
    (h : G.Reachable u v) :
    ∃ p, G.IsPath p ∧ p.head? = some u ∧ p.getLast? = some v := by
  induction h with
  | refl => exact ⟨[u], ⟨G.isWalk_singleton hu, by simp⟩, rfl, rfl⟩
  | @tail v w _ hvw ih =>
    obtain ⟨p, ⟨⟨hne, hmem, hchain⟩, hnodup⟩, hhead, hlast⟩ := ih
    by_cases hw : w ∈ p
    · obtain ⟨s, t, hsplit⟩ := List.mem_iff_append.mp hw
      have hpre : s ++ [w] <+: p := ⟨t, by simp [hsplit]⟩
      have hs : s ++ [w] ≠ [] := by simp
      refine ⟨s ++ [w], ⟨⟨hs, fun x hx => hmem x (hpre.subset hx),
        hchain.prefix hpre⟩, hpre.nodup hnodup⟩, ?_, by simp⟩
      rw [List.head?_eq_some_head hs, hpre.head hs, ← List.head?_eq_some_head]
      exact hhead
    · refine ⟨p ++ [w], ⟨⟨by simp, ?_, ?_⟩, ?_⟩, ?_, by simp⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hmem x hx
        · obtain rfl := List.mem_singleton.mp hx
          exact G.adj_mem_right hvw
      · refine hchain.append (List.isChain_singleton w) ?_
        simpa [hlast, Adj] using hvw
      · rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons]
        exact ⟨hw, hnodup⟩
      · rw [List.head?_append_of_ne_nil p hne]
        exact hhead

/-- A nonempty closed walk through {lit}`u` exists exactly when a simple
directed cycle through {lit}`u` exists, including a one-edge self-loop. -/
theorem transGen_self_iff_exists_cycle (u : V) :
    Relation.TransGen G.Adj u u ↔ ∃ p v, G.IsCycle p u v := by
  rw [Relation.TransGen.tail'_iff]
  constructor
  · rintro ⟨v, huv, hvu⟩
    obtain ⟨p, hp, hhead, hlast⟩ := G.exists_isPath_of_reachable (G.adj_mem_right hvu) huv
    exact ⟨p, v, hp, hhead, hlast, hvu⟩
  · rintro ⟨p, v, hp, hhead, hlast, hvu⟩
    exact ⟨v, G.reachable_of_isWalkFromTo ⟨hp.1, hhead, hlast⟩, hvu⟩

/-- The total number of directed edges of {lit}`G`, counted as the sum of
out-degrees over the vertex set. -/
noncomputable def edgeCount (G : Graph V) : Nat :=
  ∑ v ∈ G.vertices, (G.adj v).card

-- Undirected graphs.

/-- An undirected graph has symmetric adjacency. -/
def Undirected (G : Graph V) : Prop :=
  ∀ u v, G.Adj u v ↔ G.Adj v u

/-- In an undirected graph, reachability is symmetric. -/
theorem reachable_symm {G : Graph V} (hund : G.Undirected)
    {u v : V} (huv : G.Reachable u v) : G.Reachable v u := by
  induction huv with
  | refl =>
      exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
      have hadj' : G.Adj _ _ := (hund _ _).mp hyz
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.tail Relation.ReflTransGen.refl hadj') ih

end Graph

end Chapter22
end CLRS
