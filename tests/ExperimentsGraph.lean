import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.Graph

/-!
# Integer graph interface, execution and independent certificate tests

The directed APIs use exact integers. The spanning-tree pair uses natural
prices and preserves the positions of parallel edges.
-/

namespace ExperimentsGraph
open CLRS.Experiments.Graph

#assert_axioms CLRS.Experiments.Graph.parse_preserves
#assert_axioms CLRS.Experiments.Graph.links_preserves
#assert_axioms CLRS.Experiments.Graph.dijkstra_correct
#assert_axioms CLRS.Experiments.Graph.dijkstra_count
#assert_axioms CLRS.Experiments.Graph.dijkstraRun_count
#assert_axioms CLRS.Experiments.Graph.dijkstraRun_frames
#assert_axioms CLRS.Experiments.Graph.dijkstraRun_checked
#assert_axioms CLRS.Experiments.Graph.check_sound
#assert_axioms CLRS.Experiments.Graph.parent_rank
#assert_axioms CLRS.Experiments.Graph.Dense.dijkstra_spec
#assert_axioms CLRS.Experiments.Graph.Dense.dijkstra_correct

private def tied : List Edge := [(0,1,0),(0,2,0),(1,2,0),(2,1,0)]

example : (CLRS.Experiments.Graph.dijkstra 4 0 tied).map (fun r =>
    (r.distances,r.predecessors,r.work)) =
    some ([some 0,some 0,some 0,none],[none,some 0,some 0,none],16) := by native_decide

private def decrease : List Edge := [(0,1,5),(0,2,2),(1,3,1),(2,1,1),(2,3,7)]

-- Equal labels remove the first pending vertex. The descending chain must
-- visit every pending entry on every deletion, including the source.
example : (parse 4 tied).map (fun g => (Dense.dijkstra g 0).2) =
      some ⟨0,4,16,3,4,0⟩ ∧
    (parse 4 [(3,2,1),(2,1,1),(1,0,1)]).map (fun g => (Dense.dijkstra g 3).2) =
      some ⟨0,3,16,3,10,0⟩ ∧
    (parse 5 decrease).map (fun g => (Dense.dijkstra g 0).2) =
      some ⟨0,5,25,6,6,0⟩ := by native_decide

example : (CLRS.Experiments.Graph.dijkstra 5 0 decrease).map Run.paths =
    some [some [0],some [0,2,1],some [0,2],some [0,2,1,3],none] := by native_decide

example : (dijkstra 5 0 decrease).map (fun r => (r.distances,r.order,r.frames[1]?)) =
    some ([some 0,some 3,some 2,some 4,none],
      [0,2,1,3,4],some [some 0,some 3,some 2,some 9,none]) := by native_decide

-- A local distance change and a zero-cost predecessor cycle both fail
-- without rerunning the solver inside the checker.
private def tamper (g : Network (Fin 4)) : Bool × Bool × Bool :=
  let r := (dijkstraRun g 0).row
  let wrong := Function.update r 1 ⟨1,[0,1]⟩
  let cycle := Function.update (Function.update r 1 ⟨0,[0,2,1]⟩) 2 ⟨0,[0,1,2]⟩
  (check g 0 r, check g 0 wrong, check g 0 cycle)

example : (parse 4 tied).map tamper = some (true,false,false) := by native_decide

example : (dijkstra 3 0 [(0,1,-1)]).isNone ∧ (dijkstra 3 3 []).isNone ∧
    (dijkstra 3 0 [(2,3,4)]).isNone ∧ (dijkstra 3 0 [(0,1,2),(0,1,4)]).isNone ∧
    (dijkstra 0 0 []).isNone ∧ (dijkstra 1 0 [(0,0,7)]).map Run.distances = some [some 0] := by
  native_decide

#assert_axioms CLRS.Experiments.Graph.bellmanFord_correct
#assert_axioms CLRS.Experiments.Graph.bellmanFordRun_correct
#assert_axioms CLRS.Experiments.Graph.bellmanFordRun_count
#assert_axioms CLRS.Experiments.Graph.BF.frames_refine
#assert_axioms CLRS.Experiments.Graph.bellmanFordRun_paths

private def signed : List Edge := [(0,1,3),(0,2,1),(1,2,-6),(2,3,2)]

example : (parse 4 signed).map (fun g =>
    let p := CLRS.Experiments.Graph.bellmanFordRun g 0
    (p.1.map Run.distances,p.2)) =
    some (some [some 0,some 3,some (-3),some (-1)],16) := by native_decide

example : ((bellmanFord 4 0 signed).join.map Run.paths) =
    some [some [0],some [0,1],some [0,1,2],some [0,1,2,3]] := by native_decide

private def isolated : List Edge := [(1,1,-1)]

example : (parse 2 isolated).map (fun g =>
    let a := CLRS.Experiments.Graph.bellmanFordRun g 0
    let b := CLRS.Experiments.Graph.bellmanFordRun g 1
    (a.1.map Run.distances,a.2,b.1.map Run.distances,b.2)) =
    some (some [some 0,none],2,none,2) := by native_decide

example : (bellmanFord 2 1 [(0,2,1)]).isNone ∧
    (bellmanFord 2 0 [(0,1,-2),(1,0,1)]).map Option.isNone = some true := by native_decide

#assert_axioms CLRS.Experiments.Graph.johnson_correct
#assert_axioms CLRS.Experiments.Graph.johnsonRun_correct
#assert_axioms CLRS.Experiments.Graph.johnsonRun_count

example : (parse 4 signed).map CLRS.Experiments.Graph.johnsonRun = some
    (some [[some 0,some 3,some (-3),some (-1)],[none,some 0,some (-6),some (-4)],
      [none,none,some 0,some 2],[none,none,none,some 0]],104) := by native_decide

example : (parse 2 isolated).map CLRS.Experiments.Graph.johnsonRun = some (none,9) ∧
    johnson 0 [] = some (some []) ∧ johnson 3 [(0,4,9)] = none := by native_decide

#assert_axioms CLRS.Experiments.Graph.Dense.johnson_spec
#assert_axioms CLRS.Experiments.Graph.Dense.johnson_projection
#assert_axioms CLRS.Experiments.Graph.Dense.johnson_correct

private def johnsonWork {n : Nat} (g : Network (Fin n)) : Dense.Work := (Dense.johnson g).2

example : (parse 4 signed).map johnsonWork = some ⟨40,4,64,12,26,16⟩ ∧
    (parse 2 isolated).map johnsonWork = some ⟨9,0,0,0,0,0⟩ ∧
    (parse 0 []).map johnsonWork = some ⟨0,0,0,0,0,0⟩ := by native_decide

-- Exhaust all 729 loopless graphs on three vertices with possible weights
-- zero and two, from every source. Also check the generated certificates.
private def tinyGraphs : List (List Edge) :=
  [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1)].foldr (fun (u,v) xs =>
    xs ++ xs.map (fun es => (u,v,0) :: es) ++ xs.map (fun es => (u,v,2) :: es)) [[]]

private def agrees (es : List Edge) : Bool :=
  match parse 3 es with
  | none => false
  | some g =>
    let rs := List.ofFn fun s => dijkstraRun g s
    (johnsonRun g).1 == some (rs.map Run.distances) &&
      (Dense.johnson g).1 == (johnsonRun g).1 &&
      (List.finRange 3).all fun s =>
        let d := dijkstraRun g s
        let (indexed,w) := Dense.dijkstra g s
        indexed.order == d.order && indexed.frames == d.frames && indexed.paths == d.paths &&
        w.comparisons == 1 && decide (w.removals ≤ 6) &&
        check g s d.row && (bellmanFordRun g s).1.map Run.distances == some d.distances

example : tinyGraphs.length = 729 ∧ tinyGraphs.all agrees := by native_decide

#assert_axioms CLRS.Experiments.Graph.prim_correct
#assert_axioms CLRS.Experiments.Graph.prim_count
#assert_axioms CLRS.Experiments.Graph.kruskal_correct
#assert_axioms CLRS.Experiments.Graph.kruskal_count

private def crossing : List Undirected := [(0,1,5),(0,2,2),(1,3,1),(2,1,1),(2,3,7)]

example : CLRS.Experiments.Graph.prim 4 0 crossing = some ([1,3,2],63) ∧
    CLRS.Experiments.Graph.kruskal 4 crossing = some ([1,2,3],52) := by native_decide

private def parallel : List Undirected := [(0,1,9),(0,1,2),(0,0,0)]

example : prim 2 0 parallel = some ([1],20) ∧ kruskal 2 parallel = some ([1],25) ∧
    prim 2 2 parallel = none ∧ kruskal 1 parallel = none := by native_decide

end ExperimentsGraph
