import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.Traversal

/-! # Executable graph refinements and comparisons -/
namespace ExperimentTraversal
open CLRS.Experiments.Graph CLRS.Experiments.Traversal
open CLRS.Experiments.Replay

#assert_axioms CLRS.Experiments.Traversal.bfs_correct
#assert_axioms CLRS.Experiments.Traversal.bfs_count
#assert_axioms CLRS.Experiments.Traversal.bfs_queue
#assert_axioms CLRS.Experiments.Traversal.dfs_correct
#assert_axioms CLRS.Experiments.Traversal.dfs_count
#assert_axioms CLRS.Experiments.Traversal.topological_correct
#assert_axioms CLRS.Experiments.Traversal.topological_count
#assert_axioms CLRS.Experiments.Traversal.scc_correct
#assert_axioms CLRS.Experiments.Traversal.scc_count
#assert_axioms CLRS.Experiments.Traversal.dag_correct
#assert_axioms CLRS.Experiments.Traversal.dag_count
#assert_axioms CLRS.Experiments.Traversal.floyd_correct
#assert_axioms CLRS.Experiments.Traversal.floyd_count
#assert_axioms CLRS.Experiments.Traversal.Floyd.frames
#assert_axioms CLRS.Experiments.Traversal.dijkstra_bellmanFord
#assert_axioms CLRS.Experiments.Traversal.johnson_floyd
#assert_axioms CLRS.Experiments.Traversal.prim_kruskal

example : (parse 5 Tour.fork).map (fun g =>
    let r := CLRS.Experiments.Traversal.bfs (unweighted g) 0
    (List.ofFn r.state.distance,r.state.parent 3,r.order,r.work)) =
    some ([some 0,some 1,some 1,some 2,none],some 1,[0,1,2,3],8) := by native_decide

example : (parse 4 Tour.fork).map (fun g =>
    let r := CLRS.Experiments.Traversal.dfs (unweighted g)
    (r.visits.map fun a => (a.vertex,a.parent,a.start,a.stop),r.work,r.clock)) =
    some ([(0,none,0,7),(1,some 0,1,4),(3,some 1,2,3),(2,some 0,5,6)],16,8) := by native_decide

example : (parse 3 [(0,1,1),(1,2,2),(2,1,3)]).map (fun g =>
    let r := CLRS.Experiments.Traversal.topological (unweighted g)
    (r.order,r.complete)) = some ([0],false) := by native_decide

example : (parse 5 Tour.rings).map (fun g =>
    (CLRS.Experiments.Traversal.scc (unweighted g)).blocks.map
      (fun c => c.sort (· ≤ ·))) = some [[0,1],[2,3],[4]] := by native_decide

example : (parse 4 signed).map (fun g =>
    let r := CLRS.Experiments.Traversal.dag g 0
    (r.labels.map snapshot,r.relaxations,r.labels.map fun row => (row 3).route)) =
    some (some [some 0,some 3,some (-3),some (-1)],8,some [0,1,2,3]) := by native_decide

example : (parse 2 isolated).map (fun g =>
    ((dag g 0).labels.isSome,(dag g 0).relaxations,(floyd g).matrix)) ==
    some (false,0,none) := by native_decide

example : (parse 4 signed).map (fun g =>
    let r := CLRS.Experiments.Traversal.floyd g
    (r.matrix,(Floyd.read r.stage.table 0 3).route,r.stage.work)) =
    some (some [[some 0,some 3,some (-3),some (-1)],[none,some 0,some (-6),some (-4)],
      [none,none,some 0,some 2],[none,none,none,some 0]],[0,1,2,3],64) := by native_decide

example : (parse 0 []).map (fun g => (floyd g).matrix) = some (some []) := by native_decide

-- Exhaust 729 signed directed graphs. Compare DAG paths whenever applicable.
private def graphs3 : List (List Edge) :=
  [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1)].foldr (fun (u,v) xs =>
    xs ++ xs.map (fun es => (u,v,-1) :: es) ++ xs.map (fun es => (u,v,2) :: es)) [[]]

private def agrees (es : List Edge) : Bool :=
  match parse 3 es with
  | none => false
  | some g =>
    let rows := (floyd g).matrix
    let ok := (topological (unweighted g)).complete
    (johnsonRun g).1 == rows && (List.finRange 3).all fun s =>
      let d := dag g s
      let bf := (bellmanFordRun g s).1.map Run.distances
      (d.labels.isSome == ok) && (!ok || d.labels.map snapshot == bf) &&
      (!g.nonnegative || some (dijkstraRun g s).distances == bf)

example : graphs3.length = 729 ∧ graphs3.all agrees := by native_decide

-- Equal weights may select different spanning trees.
private def equalCosts (es : List Undirected) : Bool :=
  let price := fun (ids : List Nat) => (ids.map fun i => (es[i]?.map (·.2.2)).getD 0).sum
  (List.range 3).all fun root =>
    (prim 3 root es).map (fun p => price p.1) == (kruskal 3 es).map (fun p => price p.1)

example : [[(1,2,1),(0,1,1),(0,2,1)],[(0,0,0),(0,1,3),(0,1,1),(1,2,4)]].all equalCosts :=
  by native_decide

end ExperimentTraversal
