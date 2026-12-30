import CLRSLean.Experiments.Traversal
import CLRSLean.Experiments.JsonInput

/-!
# Chapter 20–23 local runner

Accept a request or a batch on standard input. A cycle is a result, including
when it lies outside the source component. Invalid requests set the exit code
to 2 without hiding other results in the same batch.
-/

open Lean (Json toJson)
open CLRS.Experiments.Graph CLRS.Experiments.Traversal

private def readEdge (edge : Json) : Except String Edge := do
  match ← edge.getArr? with
  | #[u,v] => return (← u.getNat?, ← v.getNat?, 1)
  | #[u,v,w] => return (← u.getNat?, ← v.getNat?, ← w.getInt?)
  | _ => throw "Each edge must be [u, v] or [u, v, weight]."

private def readSource (input : Json) (n : Nat) : Except String (Fin n) := do
  let s ← input.getObjValAs? Nat "source"
  if h : s < n then return ⟨s,h⟩ else throw "Source vertex is outside the graph."

private def result (name state : String) (work : Nat) (unit : String)
    (fields : List (String × Json)) : Json :=
  Json.mkObj ([("algorithm",toJson name),("status",toJson state),
    ("work",toJson work),("unit",toJson unit)] ++ fields)

private def backtrack {n : Nat} (parent : Fin n → Option (Fin n)) :
    Nat → Fin n → Option (List Nat)
  | 0, v => some [v.val]
  | d+1, v => do
    let p ← parent v
    return (← backtrack parent d p) ++ [v.val]

private def breadth {n : Nat} (g : Network (Fin n)) (s : Fin n) : Json :=
  let r := bfs (unweighted g) s
  let paths := List.ofFn fun v => (r.state.distance v).bind (backtrack r.state.parent · v)
  result "bfs" "ok" r.work "dequeues and adjacency visits" [
    ("source",toJson s.val),("order",toJson (r.order.map Fin.val)),
    ("enqueues",toJson (1 + r.enqueued)),("dequeues",toJson r.order.length),
    ("distances",toJson (List.ofFn r.state.distance)),("paths",toJson paths),
    ("predecessors",toJson (List.ofFn fun v => (r.state.parent v).map Fin.val))]

private def depth {n : Nat} (g : Network (Fin n)) : Json :=
  let r := dfs (unweighted g)
  let visits := r.visits.map fun a =>
    Json.mkObj [("vertex",toJson a.vertex.val),("parent",toJson (a.parent.map Fin.val)),
      ("discover",toJson a.start),("finish",toJson a.stop)]
  result "dfs" "ok" r.work "root tests, arcs and stack events" [
    ("visits",toJson visits),("order",toJson (r.visits.map fun a => a.vertex.val))]

private def shortest {n : Nat} (g : Network (Fin n)) (s : Fin n) : Json :=
  let r := dag g s
  let out := result "dag-shortest" (if r.labels.isSome then "ok" else "cycle")
    (r.setup + r.relaxations) "source probes and arc removals, then vertex and arc visits"
  let common := [("source",toJson s.val),("order",toJson (r.order.map Fin.val)),
    ("setupWork",toJson r.setup),("relaxationWork",toJson r.relaxations)]
  match r.labels with
  | none => out common
  | some row =>
    let rr : Run n := ⟨row,[],[],r.relaxations⟩
    out (common ++ [("distances",toJson rr.distances),("paths",toJson rr.paths),
      ("predecessors",toJson rr.predecessors),("checked",toJson (check g s row))])

private def allPairs {n : Nat} (g : Network (Fin n)) : Json :=
  let r := floyd g
  match r.matrix with
  | none => result "floyd-warshall" "negative-cycle" r.stage.work "pivot cell updates"
      [("scope",toJson "whole graph")]
  | some rows =>
    let paths := List.ofFn fun i =>
      Run.paths ⟨Floyd.read r.stage.table i,[],[],0⟩
    result "floyd-warshall" "ok" r.stage.work "pivot cell updates" [
      ("matrix",toJson rows),("paths",toJson paths),("frames",toJson r.stage.frames)]

private def dispatch (input : Json) : Except String Json := do
  let name ← input.getObjValAs? String "algorithm"
  let n ← input.getObjValAs? Nat "n"
  let raw ← (← input.getObjVal? "edges").getArr?
  if n > 32 || raw.size > 512 then throw "At most 32 vertices and 512 edges are allowed."
  if name == "floyd-warshall" && n > 8 then throw "Floyd–Warshall accepts up to 8 vertices."
  let edges ← raw.toList.mapM readEdge
  if edges.any (fun e => e.1 ≥ n || e.2.1 ≥ n) then throw "Invalid edge endpoint."
  let some g := parse n edges | throw "Duplicate directed arc."
  match name with
  | "bfs" => return breadth g (← readSource input n)
  | "dfs" => return depth g
  | "topological-sort" =>
    let r := topological (unweighted g)
    return result name (if r.complete then "ok" else "cycle") r.work
      "source probes and arc removals" [("order",toJson (r.order.map Fin.val))]
  | "scc" =>
    let r := scc (unweighted g)
    let blocks := r.blocks.map fun c => (c.sort (· ≤ ·)).map Fin.val
    return result name "ok" r.work "dequeues and adjacency visits" [("blocks",toJson blocks)]
  | "dag-shortest" => return shortest g (← readSource input n)
  | "floyd-warshall" => return allPairs g
  | _ => throw "Choose bfs, dfs, topological-sort, scc, dag-shortest or floyd-warshall."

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
