import CLRSLean.Experiments.Traversal.Order
import CLRSLean.Experiments.Graph.Certificate

/-!
# Signed shortest paths in topological order

Materialize outgoing rows once. The pass visits each vertex and relaxes
each arc once, using the same counted scan as Bellman–Ford. The order
builder is charged separately, including rejection of a cycle.
-/
namespace CLRS.Experiments.Traversal

open CLRS.Experiments.Graph
open CLRS.Chapter24 WeightedGraph

variable {n : Nat}

namespace Paths

def outgoing (g : Network (Fin n)) (u : Fin n) :=
  g.edges.filter (fun e => e.1 == u)

theorem scan_eq (g : Network (Fin n)) (u : Fin n) (r : Row (Fin n)) :
    value (BF.scan g r (outgoing g u) r).1 = g.model.relaxFrom (value r) u := by
  funext v
  apply eq_of_forall_le_iff
  intro a
  simp [BF.scan_le,outgoing,Adj, Network.model]
  split <;> simp_all <;> grind

abbrev Rows (n : Nat) := Fin n → List (Fin n × Fin n)

def pass (g : Network (Fin n)) (rows : Rows n) :
    List (Fin n) → Row (Fin n) → Row (Fin n) × Nat
  | [],r => (r,0)
  | u :: us,r =>
    let q := BF.scan g r (rows u) r
    let p := pass g rows us q.1
    (p.1,1 + q.2 + p.2)

theorem pass_eq (g : Network (Fin n)) (vs : List (Fin n)) (r : Row (Fin n)) :
    value (pass g (outgoing g) vs r).1 =
      vs.foldl (fun d u => g.model.relaxFrom d u) (value r) := by
  induction vs generalizing r with
  | nil => rfl
  | cons u vs ih => simp [pass,ih,scan_eq]

theorem pass_paths (g : Network (Fin n)) (s : Fin n) (vs : List (Fin n))
    (r : Row (Fin n)) (hr : ∀ v, Realizes g s r v) :
    ∀ v, Realizes g s (pass g (outgoing g) vs r).1 v := by
  induction vs generalizing r with
  | nil => exact hr
  | cons u vs ih =>
    exact ih _ (BF.scan_realizes g s r hr (outgoing g u) (fun _ h => (List.mem_filter.mp h).1) r hr)

theorem pass_work (g : Network (Fin n)) (vs : List (Fin n)) (r : Row (Fin n)) :
    (pass g (outgoing g) vs r).2 =
      vs.length + (vs.map fun u => (outgoing g u).length).sum := by
  induction vs generalizing r with
  | nil => rfl
  | cons u vs ih => simp only [pass, BF.visits, ih,List.length_cons,List.map_cons,List.sum_cons]; omega

theorem outgoing_sum (es : List (Fin n × Fin n)) :
    (∑ u : Fin n, (es.filter (fun e => e.1 == u)).length) = es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he (u : Fin n) : ((e::es).filter (fun t => t.1 == u)).length =
        (es.filter (fun t => t.1 == u)).length + if e.1 = u then 1 else 0 := by
      by_cases h : e.1 = u <;> simp [h]
    simp only [he, Finset.sum_add_distrib, ih]
    simp

theorem full_pass (g : Network (Fin n)) (vs : List (Fin n))
    (ho : g.model.IsTopoOrder vs) (s : Fin n) :
    let r := pass g (outgoing g) vs (initial s)
    (∀ v, g.model.IsShortestDist s v (value r.1 v) ∧ Realizes g s r.1 v) ∧
    r.2 = n + g.edges.length := by
  have he : value (initial s) = fun v => if v = s then 0 else ⊤ := by
    funext v
    simp only [value,initial]; split <;> simp
  have hu : vs.toFinset = Finset.univ := by ext v; simp [ho.2.1]
  have hlen : vs.length = n := by rw [← List.toFinset_card_of_nodup ho.1, hu]; simp
  refine ⟨fun v => ⟨?_,pass_paths g s vs _ (BF.rounds_realizes g s 0) v⟩,?_⟩
  · rw [pass_eq,he]
    exact g.model.dagRelax_isShortestDist s ho v
  · rw [pass_work, hlen, ← List.sum_toFinset _ ho.1,hu]
    exact congrArg (n + ·) (outgoing_sum g.edges)

theorem topo_spec (g : Network (Fin n)) :
    let t := topological (unweighted g)
    (t.complete ↔ g.model.IsAcyclic) ∧
    (t.complete → g.model.IsTopoOrder t.order) := by
  obtain ⟨ok,spec⟩ := topological_correct (unweighted g)
  have hr : (unweighted g).Adj = g.model.Adj := by
    funext u v
    simp [adjacency,Adj]
  refine ⟨ok.trans (by unfold CLRS.Chapter22.Graph.IsDAG IsAcyclic; rw [hr]),?_⟩
  intro h
  obtain ⟨hp,hm,ho⟩ := spec h
  refine ⟨hp,fun v => (hm v).mpr (Finset.mem_univ _),?_⟩
  exact fun u v e => ho u (Finset.mem_univ _) v (show (unweighted g).Adj u v from hr ▸ e)

end Paths

structure DAGResult (n : Nat) where
  order : List (Fin n)
  labels : Option (Row (Fin n))
  setup : Nat
  relaxations : Nat

def dag (g : Network (Fin n)) (s : Fin n) : DAGResult n :=
  let t := topological (unweighted g)
  if t.complete then
    let rows := Vector.ofFn (Paths.outgoing g)
    let r := Paths.pass g rows.get t.order (initial s)
    ⟨t.order,some r.1,t.work,r.2⟩
  else ⟨t.order,none,t.work,0⟩

theorem dag_correct (g : Network (Fin n)) (s : Fin n) :
    ((dag g s).labels = none ↔ ¬g.model.IsAcyclic) ∧
    ∀ r, (dag g s).labels = some r → g.model.IsTopoOrder (dag g s).order ∧
      ∀ v, g.model.IsShortestDist s v (value r v) ∧ Realizes g s r v := by
  obtain ⟨ok,ho⟩ := Paths.topo_spec g
  have he : (Vector.ofFn (Paths.outgoing g)).get = Paths.outgoing g := by funext u; simp
  unfold dag
  dsimp only
  split
  · next h =>
    simp only [he,ok.mp h]
    refine ⟨by simp,?_⟩
    rintro r h'
    cases h'
    exact ⟨ho h,(Paths.full_pass g _ (ho h) s).1⟩
  · next h => simp [← ok,h]

theorem dag_count (g : Network (Fin n)) (s : Fin n) :
    (dag g s).setup ≤ n*n + edgeSlots (unweighted g) ∧
    (dag g s).relaxations = if (dag g s).labels.isSome then n + g.edges.length else 0 := by
  have he : (Vector.ofFn (Paths.outgoing g)).get = Paths.outgoing g := by funext u; simp
  unfold dag
  dsimp only
  split
  · next h =>
    simp only [he, Option.isSome_some,↓reduceIte]
    exact ⟨topological_count _,(Paths.full_pass g _ ((Paths.topo_spec g).2 h) s).2⟩
  · exact ⟨topological_count _,rfl⟩

end CLRS.Experiments.Traversal
