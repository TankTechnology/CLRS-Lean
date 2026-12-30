import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.SortedKruskal
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.ArrayPrim.Indexed

/-!
# Chapter 21 experiments from ordinary edge lists

A list position is the identity of an undirected edge. This preserves
parallel edges and gives each self-loop two incidences. The chapter's
algorithms consume the same identifiers and natural-number prices. The
work counters exclude building rows and rendering the answer.
-/

namespace CLRS.Experiments.Graph

open CLRS.MST ExecutablePrim StatefulKruskal

abbrev Undirected := Nat × Nat × Nat
abbrev Links (n : Nat) := List (Fin n × Fin n × Nat)

def links (n : Nat) (es : List Undirected) : Option (Links n) :=
  es.mapM fun (u,v,w) =>
    if h : u < n ∧ v < n then some (⟨u,h.1⟩,⟨v,h.2⟩,w) else none

namespace Spanning

variable {n : Nat} (es : Links n)

def graph : FiniteGraph (Fin n) (Fin es.length) where
  src e := (es.get e).1
  dst e := (es.get e).2.1
  vertices := Finset.univ
  edges := Finset.univ
  src_mem := by simp
  dst_mem := by simp

def weight (e : Fin es.length) := (es.get e).2.2

def adjacency : ArrayPrim.Adjacency (graph es) where
  rows := Vector.ofFn fun u =>
    ((graph es).edges.sort (· ≤ ·)).flatMap (ArrayPrim.incidences (graph es).toGraph u)
  represents := by intro u; simp

def grow (root : Fin n) : List Nat × Nat :=
  let res := ArrayPrim.Indexed.execute (adjacency es) (weight es) root
  (res.1.map Fin.val,res.2)

def forest : List Nat × Nat :=
  let res := runUnsorted (weight es) (graph es).toGraph (List.finRange es.length)
  ((res.state.selected.sort (· ≤ ·)).map Fin.val,res.work)

/-- Interpret the actual returned identifiers as the selected edges. -/
def selected (ids : List Nat) : Finset (Fin es.length) :=
  Finset.univ.filter fun e => e.val ∈ ids

theorem selected_map (ids : List (Fin es.length)) :
    selected es (ids.map Fin.val) = ids.toFinset := by
  ext v
  simp [selected,List.mem_map,Fin.val_inj]

theorem accumulation (ids : List (Fin es.length)) (a : Finset (Fin es.length)) :
    CLRS.MST.prim ids a = ids.toFinset ∪ a := by
  induction ids generalizing a with
  | nil => simp [CLRS.MST.prim]
  | cons i ids ih =>
    rw [CLRS.MST.prim, ih]
    ext e
    simp

/-- The book proof quantifies over a mathematical connected component.
No oracle is needed at run time. -/
private theorem hasOracle (g : CLRS.MST.Graph (Fin n) (Fin es.length)) :
    ∃ c : ComponentOracle g, ExactComponentOracle g c := by
  classical
  let c : ComponentOracle g := {
    component := fun a u => Finset.univ.filter (g.ConnectedIn a u)
    mem_self := by
      intro a u
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Graph.connected_refl _ _ _⟩
    closed_src := by
      intro a u e he hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Graph.connected_trans
        (Finset.mem_filter.mp hu).2 (Graph.connected_of_mem_edge he)⟩
    closed_dst := by
      intro a u e he hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Graph.connected_trans
        (Finset.mem_filter.mp hu).2 (Graph.connected_symm (Graph.connected_of_mem_edge he))⟩ }
  exact ⟨c,by intro a u v; simp [c]⟩

theorem grow_mst (root : Fin n) (hc : (graph es).Spans (graph es).edges) :
    (graph es).IsMinimumSpanningTree (weight es) (selected es (grow es root).1) := by
  obtain ⟨c,he⟩ := hasOracle es (graph es).toGraph
  have h := ArrayPrim.Indexed.execute_minimum_spanning_tree (adjacency es) c (weight es) root
    he (by intro a f _; exact Finset.mem_univ _) (Finset.mem_univ _) hc
  rw [accumulation,Finset.union_empty] at h
  simpa only [grow,selected_map] using h

theorem forest_mst (hc : (graph es).Spans (graph es).edges) :
    (graph es).IsMinimumSpanningTree (weight es) (selected es (forest es).1) := by
  simp only [forest,selected_map,Finset.sort_toFinset]
  exact runUnsorted_mst _ _ _ (by simp [graph]) hc

theorem grow_work (root : Fin n) :
    (grow es root).2 ≤ (2*n + 2*es.length) * (Nat.clog 2 n + 2) := by
  have he : (graph es).edges.card = es.length := by simp [graph]
  simpa only [he,grow] using ArrayPrim.Indexed.execute_cost_le (adjacency es) (weight es) root

theorem forest_work :
    (forest es).2 ≤ comparisonSortWork es.length + es.length +
      18 * (es.length + n) * CLRS.Chapter21.Analysis.inverseAckermann n := by
  simpa only [List.length_finRange,forest] using
    runUnsorted_work (weight es) (graph es).toGraph (List.finRange es.length)

end Spanning
open Spanning

def prim (n source : Nat) (es : List Undirected) : Option (List Nat × Nat) :=
  if h : source < n then (links n es).map fun ls => grow ls ⟨source,h⟩ else none

def kruskal (n : Nat) (es : List Undirected) := (links n es).map forest

variable {n source : Nat} {es : List Undirected} {out : List Nat × Nat}

theorem prim_correct (ho : prim n source es = some out) :
    ∃ ls, links n es = some ls ∧ ((graph ls).Spans (graph ls).edges →
      (graph ls).IsMinimumSpanningTree (weight ls) (selected ls out.1)) := by
  unfold prim at ho
  split at ho
  · obtain ⟨ls,h,rfl⟩ := Option.map_eq_some_iff.mp ho
    exact ⟨ls,h,grow_mst _ _⟩
  · contradiction

theorem kruskal_correct (ho : kruskal n es = some out) :
    ∃ ls, links n es = some ls ∧ ((graph ls).Spans (graph ls).edges →
      (graph ls).IsMinimumSpanningTree (weight ls) (selected ls out.1)) := by
  obtain ⟨ls,h,rfl⟩ := Option.map_eq_some_iff.mp ho
  exact ⟨ls,h,forest_mst _⟩

theorem links_preserves {es : List Undirected} {ls : Links n} (ok : links n es = some ls) :
    ls.map (fun (u,v,w) => (u.val,v.val,w)) = es := by
  induction es generalizing ls with
  | nil => simp [links] at ok; simp [ok.symm]
  | cons e es ih =>
    obtain ⟨u,v,w⟩ := e
    simp only [links,List.mapM_cons] at ok
    split at ok
    · cases he : links n es with
      | none => simp [links] at he; simp [he] at ok
      | some tail =>
        have hl := ih he
        simp [links] at he
        simp [he] at ok
        rw [← ok]
        simp [hl]
    · simp at ok

theorem links_length {ls : Links n} (h : links n es = some ls) : ls.length = es.length := by
  simpa using congrArg List.length (links_preserves h)

theorem prim_count (ho : prim n source es = some out) :
    out.2 ≤ (2*n + 2*es.length) * (Nat.clog 2 n + 2) := by
  unfold prim at ho
  split at ho
  · obtain ⟨ls,h,rfl⟩ := Option.map_eq_some_iff.mp ho
    rw [← links_length h]
    exact grow_work _ _
  · contradiction

theorem kruskal_count (ho : kruskal n es = some out) :
    out.2 ≤ comparisonSortWork es.length + es.length +
      18 * (es.length + n) * CLRS.Chapter21.Analysis.inverseAckermann n := by
  obtain ⟨ls,h,rfl⟩ := Option.map_eq_some_iff.mp ho
  rw [← links_length h]
  exact forest_work _

end CLRS.Experiments.Graph
