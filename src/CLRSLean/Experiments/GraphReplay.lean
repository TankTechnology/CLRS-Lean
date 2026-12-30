import CLRSLean.Experiments.Graph.Johnson
import CLRSLean.Experiments.Replay

/-!
# Integer graph replays

The same negative self-loop is used to compare reachability from a single
source with detection from an added super-source. Empty labels denote infinity.
-/

namespace CLRS.Experiments.Replay
open Graph

def labels (ds : List (Option Int)) : List String :=
  ds.map fun d => (d.map toString).getD "∞"

def arcs (es : List Edge) : String :=
  String.intercalate ", " (es.map fun (u,v,w) => s!"{u} → {v} ({w})")

def graphInput (n s : Nat) (es : List Edge) :=
  s!"Vertices 0…{n-1} · source {s} · {arcs es}"

def shortest (name : String) (n s : Nat) (es : List Edge) : Option Sample := do
  match h : dijkstra n s es with
  | none => none
  | some r =>
    let steps := r.order.zipWith (fun u row =>
      Frame.mk s!"Settle vertex {u}" (labels row)
        "Tentative distances by vertex. Infinity is an unreached vertex.") r.frames
    let ds := String.intercalate ", " (labels r.distances)
    let routes := String.intercalate " · " (r.paths.filterMap (fun p => p.map values))
    return ⟨name, graphInput n s es, s!"Distances [{ds}] · paths {routes}", steps,
      exactWork r.work (n*n) "dense target probes" "n²" (by
        obtain ⟨_, _, _, _, hcnt, _⟩ := dijkstra_correct h
        exact hcnt)⟩

def bellman (name : String) (n s : Nat) (es : List Edge) : Option Sample := do
  let g ← Graph.parse n es
  if hs : s < n then
    let u : Fin n := ⟨s,hs⟩
    let r := bellmanFordRun g u
    let frames := (BF.rounds g (List.finRange n) u (n-1)).frames
    let steps := frames.zipIdx.map fun (row,i) =>
      Frame.mk s!"After {i} relaxation rounds" (labels row)
        s!"Best distances using at most {i} edges from the source"
    let result := match r.1 with
      | none => "Reachable negative cycle"
      | some z => "Distances [" ++ String.intercalate ", " (labels z.distances) ++ "]"
    return ⟨name, graphInput n s es, result,
      steps ++ [⟨"Final edge scan", [], result⟩],
      exactWork r.2 (n*g.edges.length) "edge visits" "n × m including the final scan"
        (bellmanFordRun_count _ _)⟩
  else none

def allPairs (name : String) (n : Nat) (es : List Edge) : Option Sample := do
  let g ← Graph.parse n es
  let r := johnsonRun g
  let aug := BF.rounds (Johnson.augment g) (Johnson.vertices n) none n
  let phase := aug.frames.zipIdx.map fun (row,i) =>
    Frame.mk s!"Potential round {i}" (labels row) "The super-source is first, followed by the original vertices."
  let (result, extra) := match r.1 with
    | none => ("Negative cycle anywhere in the graph",
        [Frame.mk "Stop before Dijkstra" [] "A final scan still allows improvement."])
    | some rows => ("All distances recovered", rows.zipIdx.map fun (row,i) =>
        Frame.mk s!"Distances from {i}" (labels row) "Original weights restored from the reweighted distances.")
  return ⟨name, s!"Vertices 0…{n-1} · {arcs es}", result, phase ++ extra,
    exactWork r.2 ((n+1)*(n+g.edges.length) + if r.1.isSome then n*(n*n) else 0)
      "edge visits and target probes" "(n + 1)(n + m) plus n³ on success" (johnsonRun_count _)⟩

def signed : List Edge := [(0,1,3),(0,2,1),(1,2,-6),(2,3,2)]
def isolated : List Edge := [(1,1,-1)]

def graphs : List Lab := [
  ⟨"dijkstra", "Which tentative distance becomes permanent next?",
    "Settling the least pending label fixes its distance. Unreachable vertices retain infinity. The dense integer model probes one row per vertex.",
    [shortest "A cheaper detour" 5 0 [(0,1,5),(0,2,2),(1,3,1),(2,1,1),(2,3,7)],
     shortest "Zero cycle and an isolate" 4 0 [(0,1,0),(0,2,0),(1,2,0),(2,1,0)]].reduceOption⟩,
  ⟨"bellman-ford", "Can a negative cycle leave a single-source answer intact?",
    "Only a cycle reachable from the chosen source can invalidate this result. Change the source on the same two-vertex graph.",
    [bellman "Unreachable cycle" 2 0 isolated, bellman "Reachable cycle" 2 1 isolated,
     bellman "Negative edge" 4 0 signed].reduceOption⟩,
  ⟨"johnson", "Why does the isolated cycle stop all-pairs search?",
    "A super-source reaches every vertex. Successful potentials make every reweighted arc nonnegative.",
    [allPairs "Isolated cycle" 2 isolated, allPairs "Negative edge" 4 signed].reduceOption⟩]

end CLRS.Experiments.Replay
