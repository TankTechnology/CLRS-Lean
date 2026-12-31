import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.Flow

/-!
# Optimizers and independent dual witnesses

Every checker sees both a valid result and corrupted data. Inputs include
isolated vertices, cancellation, repeated costs and empty partitions.
-/

namespace ExperimentFlow

open CLRS.Experiments

attribute [local instance] Bipartite.sumOrder

#assert_axioms CLRS.Experiments.EK.edmondsKarp_correct
#assert_axioms CLRS.Experiments.EK.edmondsKarp_work
#assert_axioms CLRS.Experiments.EK.edmondsKarp_sparse_work
#assert_axioms CLRS.Experiments.EK.edmondsKarp_checked
#assert_axioms CLRS.Experiments.EK.check_sound
#assert_axioms CLRS.Experiments.EK.Layer.found
#assert_axioms CLRS.Experiments.EK.Path.increase
#assert_axioms CLRS.Experiments.EK.Path.amount_eq
#assert_axioms CLRS.Experiments.Bipartite.matching_correct
#assert_axioms CLRS.Experiments.Bipartite.matching_work
#assert_axioms CLRS.Experiments.Bipartite.matching_checked
#assert_axioms CLRS.Experiments.Bipartite.check_sound
#assert_axioms CLRS.Experiments.Bipartite.direct_agrees
#assert_axioms CLRS.Experiments.Assignment.hungarian_correct
#assert_axioms CLRS.Experiments.Assignment.hungarian_work
#assert_axioms CLRS.Experiments.Assignment.hungarian_operation_bound
#assert_axioms CLRS.Experiments.Assignment.probe_spec
#assert_axioms CLRS.Experiments.Assignment.patch_spec
#assert_axioms CLRS.Experiments.Assignment.hungarian_checked
#assert_axioms CLRS.Experiments.Assignment.check_sound
#assert_axioms CLRS.Experiments.Assignment.update_valid
#assert_axioms CLRS.Experiments.Assignment.edit_eq

private def repeatArc := EK.fromEdges (0 : Fin 3) 2 (by decide)
  [(0,1,1),(0,1,2),(1,0,4),(1,2,2)]

private def reroute := EK.fromEdges (0 : Fin 6) 5 (by decide)
  [(0,1,1),(0,2,1),(1,3,1),(1,4,1),(2,3,1),(3,5,1),(4,5,1)]

example :
    let z := CLRS.Experiments.EK.edmondsKarp repeatArc
    EK.value repeatArc z.state.f = 2 ∧ EK.capacity repeatArc z.cut = 2 ∧
    z.probes = 18 ∧ EK.check repeatArc z.state.f z.cut = true ∧
    EK.check repeatArc z.state.f {0} = false ∧
    EK.check repeatArc (fun _ _ => 0) z.cut = false ∧
    EK.check repeatArc (Function.update z.state.f 1 (fun _ => 0)) z.cut = false := by
  native_decide

example :
    let z := EK.edmondsKarp reroute
    EK.value reroute z.state.f = 2 ∧ z.state.f 1 3 = 0 ∧
    z.events.map (fun e => e.route.map Fin.val) = [[0,1,3,5],[0,2,3,1,4,5]] := by
  native_decide

example :
    let g := EK.fromEdges (0 : Fin 3) 2 (by decide) [(0,1,2),(1,2,0)]
    let r := EK.edmondsKarp g
    r.events.isEmpty ∧ r.cut = {0,1} ∧ EK.value g r.state.f = 0 ∧
    EK.check g r.state.f r.cut = true := by
  native_decide

private def star := Bipartite.fromEdges 3 2 [(0,1),(1,1),(2,1)]

example :
    let z := CLRS.Experiments.Bipartite.matching star
    z.edges.card = 1 ∧ z.vertices = {Sum.inr 1} ∧ Bipartite.check star z.edges z.vertices ∧
    Bipartite.check star z.edges {Sum.inl 0} = false ∧
    Bipartite.check star {(.inl 0,.inr 0)} z.vertices = false ∧
    Bipartite.check star {(.inl 0,.inr 1),(.inl 1,.inr 1)} {Sum.inr 1,Sum.inl 0} = false := by
  native_decide

private def agrees (es : Finset (ℕ × ℕ)) : Bool :=
  let g := Bipartite.graph 2 3 fun i j => decide ((i.val,j.val) ∈ es)
  let r := Bipartite.matching g
  Bipartite.check g r.edges r.vertices && Bipartite.directSize g == r.edges.card

-- All 64 labeled simple bipartite graphs with partitions of sizes two and three.
example :
    ∀ es ∈ ((Finset.range 2) ×ˢ (Finset.range 3)).powerset, agrees es = true := by
  native_decide

example :
    let g := Bipartite.fromEdges 0 2 []
    let r := Bipartite.matching g
    Bipartite.check g r.edges r.vertices ∧ r.edges.card = 0 ∧ r.vertices.card = 0 := by
  native_decide

private def costs := Assignment.fromRows [[4,1,3],[2,0,5],[3,2,2]] (by decide)

example :
    let x := CLRS.Experiments.Assignment.hungarian costs
    let s := x.state
    Bipartite.pairs s.M.edges = [(0,1),(1,0),(2,2)] ∧ Assignment.primal costs s.M.edges = 5 ∧
    Assignment.dual costs s.y = 5 ∧ Assignment.scans x.events = 11 ∧
    Assignment.scans x.events + x.charges.total = 38 ∧
    Assignment.check costs s.M.edges s.y ∧ Assignment.check costs ∅ s.y = false ∧
    Assignment.check costs s.M.edges (fun _ => 0) = false ∧
    Assignment.check costs s.M.edges (fun v => s.y v + 1) = false := by
  native_decide

-- Row 1 displaces row 0. The second phase erases one edge and inserts two.
example :
    let p := Assignment.fromRows [[0,1],[0,9]] (by decide)
    let r := Assignment.hungarian p
    Bipartite.pairs r.state.M.edges = [(0,1),(1,0)] ∧
    Assignment.scans r.events = 5 ∧
    r.charges = { seeded := 4, filtered := 2, refreshed := 1, labels := 5,
                  probes := 2, reverseProbes := 1, edits := 4 } ∧
    Assignment.check p r.state.M.edges r.state.y := by
  native_decide

example :
    let p := Assignment.fromRows [[-4,-4],[-4,-4]] (by decide)
    let z := Assignment.hungarian p
    Assignment.primal p z.state.M.edges = -8 ∧ Assignment.dual p z.state.y = -8 ∧
    Assignment.check p z.state.M.edges z.state.y := by
  native_decide

example :
    let p := Assignment.fromRows [] (by decide)
    let r := Assignment.hungarian p
    Assignment.scans r.events = 0 ∧ r.charges.total = 0 ∧
    Assignment.check p r.state.M.edges r.state.y := by
  native_decide

end ExperimentFlow
