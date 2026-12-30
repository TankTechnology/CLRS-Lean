import CLRSLean.Experiments.Traversal.Floyd
import CLRSLean.Experiments.Graph.Spanning

/-! # Agreement across independent algorithms on the same inputs -/
namespace CLRS.Experiments.Traversal
open CLRS.Experiments.Graph
open CLRS.Chapter24 WeightedGraph
variable {n : Nat}

theorem unique_label {g : Network (Fin n)} {s v : Fin n} {a b : Distance}
    (ha : g.model.IsShortestDist s v (embed a)) (hb : g.model.IsShortestDist s v (embed b)) :
    a = b := by
  apply le_antisymm <;> apply embed_le.mp
  · rcases hb.2 with ht|⟨p,hp,hw⟩
    · rw [ht]; exact le_top
    · exact (ha.1 p hp).trans_eq hw
  · rcases ha.2 with ht|⟨p,hp,hw⟩
    · rw [ht]; exact le_top
    · exact (hb.1 p hp).trans_eq hw

/-- A nonnegative graph rules out a reachable negative cycle. Distances
are unique, even when the predecessor routes differ. -/
theorem dijkstra_bellmanFord (g : Network (Fin n)) (s : Fin n) (hn : g.nonnegative) :
    (bellmanFordRun g s).1.map Run.distances = some (dijkstraRun g s).distances := by
  have h := g.nonnegative_iff.mp hn
  obtain ⟨fail,ok⟩ := bellmanFordRun_correct g s
  cases he : (bellmanFordRun g s).1 with
  | none =>
    exact False.elim ((g.model.noNegCycle_of_nonneg h).not_reachable _ (fail.mp he))
  | some r =>
    have costs (v : Fin n) : (r.row v).cost = ((dijkstraRun g s).row v).cost :=
      unique_label (g := g) ((ok r he).2 v) (dijkstraRun_correct g s v h)
    simp only [Option.map_some,Run.distances,snapshot,costs]

theorem unique_matrix {g : Network (Fin n)} {a b : Floyd.Matrix}
    (ha : Johnson.Valid g a) (hb : Johnson.Valid g b) : a = b := by
  apply List.ext_getElem (ha.1.trans hb.1.symm)
  intro i ia ib
  let u : Fin n := ⟨i,ha.1 ▸ ia⟩
  obtain ⟨ra,ga,la,va⟩ := ha.2 u
  obtain ⟨rb,gb,lb,vb⟩ := hb.2 u
  change a[i]? = _ at ga
  change b[i]? = _ at gb
  rw [List.getElem?_eq_getElem ia] at ga
  rw [List.getElem?_eq_getElem ib] at gb
  rw [Option.some.inj ga,Option.some.inj gb]
  apply List.ext_getElem (la.trans lb.symm)
  intro j ja jb
  let v : Fin n := ⟨j,la ▸ ja⟩
  obtain ⟨x,gx,vx⟩ := va v
  obtain ⟨y,gy,vy⟩ := vb v
  change ra[j]? = _ at gx
  change rb[j]? = _ at gy
  rw [List.getElem?_eq_getElem ja] at gx
  rw [List.getElem?_eq_getElem jb] at gy
  rw [Option.some.inj gx,Option.some.inj gy]
  exact unique_label vx vy

/-- Both algorithms reject the same signed networks. Success includes
entrywise agreement about unreachable ordered pairs. -/
theorem johnson_floyd (g : Network (Fin n)) :
    (johnsonRun g).1 = (floyd g).matrix := by
  obtain ⟨hf,hj⟩ := johnsonRun_correct g
  obtain ⟨ff,fw,_⟩ := floyd_correct g
  cases h : (johnsonRun g).1 with
  | none => exact (ff.mpr (hf.mp h)).symm
  | some a =>
    cases e : (floyd g).matrix with
    | none => rw [hf.mpr (ff.mp e)] at h; contradiction
    | some b => exact congrArg some (unique_matrix (hj a h) (fw b e))

open Spanning

/-- Distinct edge IDs and ties are allowed. Connectivity is needed for the
minimum spanning tree specification. -/
theorem prim_kruskal (es : Links n) (root : Fin n)
    (hc : (graph es).Spans (graph es).edges) :
    CLRS.MST.weight (weight es) (selected es (grow es root).1) =
    CLRS.MST.weight (weight es) (selected es (forest es).1) := by
  have h₁ := grow_mst es root hc
  have h₂ := forest_mst es hc
  exact le_antisymm (h₁.2 _ h₂.1) (h₂.2 _ h₁.1)

end CLRS.Experiments.Traversal
