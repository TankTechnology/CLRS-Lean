import CLRSLean.Experiments.Traversal.Components
import CLRSLean.Experiments.Traversal.DFS
import CLRSLean.Experiments.Traversal.Compare
import CLRSLean.Experiments.GraphReplay

/-!
# Chapter 20–23 traversal experiments

The Floyd frames show complete materialized matrices in pivot order.
The other panels explain the returned dequeue order, parent forest,
elimination prefix or component partition. They summarize the returned
data and do not claim to show the entire internal state at each step.
-/

namespace CLRS.Experiments.Replay

open Graph Traversal

namespace Tour

def edges (n : Nat) (es : List Edge) :=
  s!"Vertices 0…{n-1} · " ++ String.intercalate ", " (es.map fun (x,y,_) => s!"{x} → {y}")

def breadth (name : String) (n source : Nat) (es : List Edge) : Option Sample := do
  let g ← Graph.parse n es
  if hs : source < n then
    let u : Fin n := ⟨source,hs⟩
    let h := unweighted g
    let r := bfs h u
    let ds := (List.finRange n).map fun v =>
      ((r.state.distance v).map toString).getD "∞"
    let steps := r.order.map fun v => Frame.mk s!"Dequeue vertex {v.val}"
      [s!"Level {r.state.level v}",
       s!"Parent {((r.state.parent v).map (toString ∘ Fin.val)).getD "—"}"]
      "Level and predecessor labels are final when the vertex leaves the queue."
    return ⟨name,edges n es ++ s!" · source {source}","Distances [" ++ String.intercalate ", " ds ++ "]",
      steps,upper r.work (n + edgeSlots h) "dequeues and adjacency visits" "n + m"
        (bfs_count h u (Finset.mem_univ _))⟩
  else none

def depth (name : String) (n : Nat) (es : List Edge) : Option Sample := do
  let g := unweighted (← Graph.parse n es)
  let r := dfs g
  let steps := r.visits.map fun a =>
    Frame.mk s!"Vertex {a.vertex.val}" [s!"Discover {a.start}", s!"Finish {a.stop}",
      s!"Parent {((a.parent.map (toString ∘ Fin.val)).getD "—")}"]
      "A summary in discovery order. Each child finishes before its parent."
  return ⟨name,edges n es,"Preorder " ++ values (r.visits.map fun a => a.vertex.val),
    steps,exactWork r.work (3*g.vertices.card + edgeSlots g)
      "root tests, arcs and stack events" "3n + m" (dfs_count _)⟩

def order (name : String) (n : Nat) (es : List Edge) : Option Sample := do
  let g := unweighted (← Graph.parse n es)
  let r := topological g
  let vs := r.order.map Fin.val
  let steps := vs.zipIdx.map fun (v,i) =>
    Frame.mk s!"Remove vertex {v}" (nums (vs.take (i+1)))
      "Every predecessor of this vertex has already left the graph."
  let result := if r.complete then "Topological order " ++ values vs else "Directed cycle"
  return ⟨name,edges n es,result, steps ++
    [Frame.mk (if r.complete then "All vertices placed" else "No remaining source")
      (nums vs) (if r.complete then "Every arc points forward."
        else "The prefix cannot be extended. The remaining vertices contain a cycle.")],
    upper r.work (n*n + edgeSlots g) "source probes and arc removals" "n² + m"
      (topological_count _)⟩

def blocks (name : String) (n : Nat) (es : List Edge) : Option Sample := do
  let g := unweighted (← Graph.parse n es)
  let r := scc g
  let cs := r.blocks.map fun c => (c.sort (· ≤ ·)).map Fin.val
  let steps := cs.zipIdx.map fun (c,i) =>
    Frame.mk s!"Component {i+1}" (nums c)
      "Every pair in this block is mutually reachable. Each vertex belongs to exactly one block."
  return ⟨name,edges n es,String.intercalate " · " (cs.map values),steps,
    upper r.work (n*(2*(n+edgeSlots g))) "dequeues and adjacency visits" "2n(n + m)"
      (scc_count _)⟩

def matrix (name : String) (n : Nat) (es : List Edge) : Option Sample := do
  let g ← Graph.parse n es
  let r := floyd g
  let steps := r.stage.frames.zipIdx.map fun (rows,i) =>
    Frame.mk (if i = 0 then "Initialize" else s!"Include pivot {i-1}")
      (rows.map fun ds => "[" ++ String.intercalate ", " (labels ds) ++ "]")
      "Rows are sources and columns are targets. The diagonal detects negative cycles after the last pivot."
  let result := match r.matrix with
    | none => "Negative cycle in the graph"
    | some rows => "Distances " ++ String.intercalate " · " (rows.map fun ds =>
        "[" ++ String.intercalate ", " (labels ds) ++ "]")
  return ⟨name,s!"Vertices 0…{n-1} · {arcs es}",result,steps,
    exactWork r.stage.work (n*(n*n)) "pivot cell updates" "n³" (floyd_count _).1⟩

def fork : List Edge := [(0,1,1),(0,2,1),(1,3,1),(2,3,1)]
def chain : List Edge := [(0,1,1),(1,2,1),(2,3,1)]
def rings : List Edge := [(0,1,1),(1,0,1),(1,2,1),(2,3,1),(3,2,1)]

end Tour

open Tour

def traversalLabs : List Lab := [
  ⟨"bfs","Which vertex discovers a shared neighbor first?",
    "The levels of dequeued vertices never decrease. Infinity marks an unreachable vertex.",
    [breadth "Shared neighbor" 4 0 fork,breadth "Reverse direction" 4 3 fork,
     breadth "Cycle and isolate" 5 0 rings].reduceOption⟩,
  ⟨"dfs","How does a depth-first search distinguish a child from a new root?",
    "A child has an incoming tree edge and its discovery and finish times lie inside those of its parent.",
    [depth "Nested calls" 4 chain,depth "Shared child" 4 fork,
     depth "Second root" 5 rings].reduceOption⟩,
  ⟨"topological-sort","Where can source elimination get stuck?",
    "Every step selects the smallest available source. An incomplete order certifies a directed cycle.",
    [order "Two available sources" 4 fork,order "Blocked after one removal" 3 [(0,1,1),(1,2,1),(2,1,1)],
     order "Self-loop" 2 [(0,0,1)]].reduceOption⟩,
  ⟨"scc","Which vertices can reach each other in both directions?",
    "Intersect forward and reverse BFS from each vertex. Repeated blocks are removed from the displayed partition.",
    [blocks "One-way bridge" 4 rings,blocks "Separate vertices" 4 chain,
     blocks "Return edge" 4 (chain ++ [(3,0,1)])].reduceOption⟩,
  ⟨"floyd-warshall","Can a detour improve a direct edge?",
    "Each pivot offers a new route to every ordered pair. A negative diagonal invalidates the all-pairs result.",
    [matrix "Negative edge" 4 signed,matrix "Negative self-loop" 2 isolated,
     matrix "Cheaper detour" 3 [(0,1,6),(0,2,1),(2,1,1)]].reduceOption⟩]

end CLRS.Experiments.Replay
