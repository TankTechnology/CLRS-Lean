import CLRSLean.Experiments.Graph
import CLRSLean.Experiments.JsonInput

/-!
# Local graph runner

Read a JSON object or an array of requests from standard input. Invalid
requests yield a structured error. A detected negative cycle is a normal
algorithm result and includes the work on that branch.
-/

open Lean (Json toJson)
open CLRS.Experiments.Graph

private def readEdge (edge : Json) : Except String Edge := do
  let #[u,v,w] ← edge.getArr? | throw "Each edge must be [u, v, weight]."
  return (← u.getNat?, ← v.getNat?, ← w.getInt?)

private def readSource (input : Json) (n : Nat) : Except String (Fin n) := do
  let s ← input.getObjValAs? Nat "source"
  if h : s < n then return ⟨s,h⟩ else throw "Source vertex is outside the graph."

private def result (name state : String) (work : Nat) (unit : String)
    (fields : List (String × Json)) : Json :=
  Json.mkObj ([("algorithm",toJson name),("status",toJson state),
    ("work",toJson work),("unit",toJson unit)] ++ fields)

private def row {n : Nat} (name unit : String) (g : Network (Fin n)) (s : Fin n)
    (r : Run n) : Json :=
  result name "ok" r.work unit [
    ("source",toJson s.val),("distances",toJson r.distances),("paths",toJson r.paths),
    ("predecessors",toJson r.predecessors),("checked",toJson (check g s r.row)),
    ("frames",toJson r.frames),("order",toJson r.order)]

private def wantsDetails (input : Json) : Except String Bool :=
  match input.getObjVal? "details" with
  | .ok value => value.getBool?
  | .error _ => pure false

private def withDetails (out : Json) (w : Dense.Work) : Json :=
  out.setObjVal! "details" (Json.mkObj [
    ("edgeVisits",toJson w.edgeVisits), ("tableWrites",toJson w.tableWrites),
    ("targetProbes",toJson w.probes), ("minimumComparisons",toJson w.comparisons),
    ("removalTests",toJson w.removals), ("restorations",toJson w.restorations),
    ("total",toJson w.total)])

private def allPairs (out : Option Dense.Matrix) (work : Nat) : Json :=
  let unit := "augmented edge visits and dense target probes"
  match out with
  | some m => result "johnson" "ok" work unit [("matrix",toJson m)]
  | none => result "johnson" "negative-cycle" work unit [("scope",toJson "whole graph")]

private def tree (name : String) (input : Json) (n : Nat) (edges : List Edge) :
    Except String Json := do
  if n = 0 then throw "A spanning tree requires a nonempty graph."
  if edges.any (fun e => e.2.2 < 0) then throw "Spanning tree weights must be nonnegative."
  let es := edges.map fun (u,v,w) => (u,v,w.toNat)
  let (out,unit) ← if name == "prim" then do
      let root ← readSource input n
      pure (prim n root.val es, "initial cells, settlements, incidences and tournament frames")
    else pure (kruskal n es, "sort comparisons, edge visits and union-find work")
  let some (ids,work) := out | throw "Invalid edge endpoint."
  -- The MST theorems assume connectedness. Diagnose incomplete output here.
  let selected := ids.filterMap fun i => es[i]?
  let price := (selected.map fun e => e.2.2).sum
  let status := if ids.length == n-1 then "ok" else "disconnected"
  return result name status work unit [("edgeIds",toJson ids),("weight",toJson price)]

private def dispatch (input : Json) : Except String Json := do
  let name ← input.getObjValAs? String "algorithm"
  let n ← input.getObjValAs? Nat "n"
  let raw ← (← input.getObjVal? "edges").getArr?
  if n > 64 || raw.size > 512 then throw "At most 64 vertices and 512 edges are allowed."
  let edges ← raw.toList.mapM readEdge
  if edges.any (fun e => e.1 ≥ n || e.2.1 ≥ n) then throw "Invalid edge endpoint."
  if name == "prim" || name == "kruskal" then return ← tree name input n edges
  let some g := parse n edges | throw "Duplicate directed arc."
  match name with
  | "dijkstra" =>
    let s ← readSource input n
    if !g.nonnegative then throw "Dijkstra requires nonnegative weights."
    if ← wantsDetails input then
      let (run,w) := Dense.dijkstra g s
      return withDetails (row name "dense target probes" g s run) w
    return row name "dense target probes" g s (dijkstraRun g s)
  | "bellman-ford" =>
    let s ← readSource input n
    let (out,work) := bellmanFordRun g s
    let unit := "edge visits including the final scan"
    match out with
    | some r => return row name unit g s r
    | none => return result name "negative-cycle" work unit [
        ("source",toJson s.val),("scope",toJson "reachable from source")]
  | "johnson" =>
    if ← wantsDetails input then
      let (out,w) := Dense.johnson g
      return withDetails (allPairs out (w.edgeVisits + w.probes)) w
    let (out,w) := johnsonRun g
    return allPairs out w
  | _ => throw "Unknown algorithm. Choose dijkstra, bellman-ford, johnson, prim or kruskal."

private def errorJson (reason : String) : Json :=
  Json.mkObj [("status",toJson "invalid"),("error",toJson reason)]

private def runOne (input : Json) : Json × Bool :=
  match dispatch input with
  | .ok output => (output,true)
  | .error reason => (errorJson reason,false)

def main : IO UInt32 := do
  let (output,valid) := match ← CLRS.Experiments.JsonInput.read with
    | .error msg => (errorJson msg,false)
    | .ok (.arr requests) =>
      if requests.size > 64 then (errorJson "At most 64 requests are allowed.",false)
      else
        let runs := requests.map runOne
        (Json.arr (runs.map Prod.fst),runs.all Prod.snd)
    | .ok request => runOne request
  IO.println output.compress
  return if valid then 0 else 2
