import CLRSLean.Experiments.Flow.Data
import CLRSLean.Experiments.JsonInput

/-!
# Certificate-producing network, matching and assignment runner

Use small instances to inspect witnesses and compare costs. The formal
theorems have no JSON size limits. See docs/experiments/flow.md.
-/

open CLRS.Experiments
open Lean (Json toJson)

attribute [local instance] Bipartite.sumOrder

private def result (name unit : String) (work limit : ℕ) (checked : Bool)
    (fields : List (String × Json)) : Except String Json := do
  if !checked then throw "Internal certificate check failed."
  return Json.mkObj ([("algorithm",toJson name),("status",toJson "ok"),
    ("checked",toJson checked),("work",toJson work),("limit",toJson limit),
    ("unit",toJson unit)] ++ fields)

private def capacityEdge (n : ℕ) (j : Json) : Except String EK.Edge := do
  let #[a,b,c] ← j.getArr? | throw "Each edge must be [source, target, capacity]."
  let u ← a.getNat?
  let v ← b.getNat?
  let w ← c.getNat?
  if u ≥ n || v ≥ n || u = v then throw "Expected distinct, in-range endpoints."
  if w > 1000000 then throw "Capacities must not exceed one million."
  return (u,v,w)

private def flow (j : Json) : Except String Json := do
  let n ← j.getObjValAs? Nat "n"
  let a ← j.getObjValAs? Nat "source"
  let b ← j.getObjValAs? Nat "sink"
  let edges ← (← j.getObjVal? "edges").getArr?
  if n > 10 || edges.size > 64 then throw "Use at most 10 vertices and 64 arcs."
  let es ← edges.toList.mapM (capacityEdge n)
  if h : a < n ∧ b < n ∧ a ≠ b then
    let G := EK.fromEdges (n := n) ⟨a,h.1⟩ ⟨b,h.2.1⟩ (by simpa [Fin.ext_iff] using h.2.2) es
    let r := EK.edmondsKarp G
    let matrix := (List.finRange n).map fun u => (List.finRange n).map (r.state.f u)
    let paths := r.events.map fun e => Json.mkObj [
      ("path",toJson (e.route.map Fin.val)),("amount",toJson e.amount)]
    return ← result "edmonds-karp" "residual tests" r.probes ((EK.budget G + 1)*n^3)
      (EK.check G r.state.f r.cut)
      [("flow",toJson matrix),("value",toJson (EK.value G r.state.f)),
       ("cut",toJson ((r.cut.sort (· ≤ ·)).map Fin.val)),
       ("capacity",toJson (EK.capacity G r.cut)),("augmentations",toJson paths)]
  else throw "Expected distinct, in-range source and sink."

private def pair (m n : ℕ) (e : Json) : Except String (ℕ × ℕ) := do
  let #[l,r] ← e.getArr? | throw "Each edge must be [left, right]."
  let i ← l.getNat?
  let j ← r.getNat?
  if i ≥ m || j ≥ n then throw "Out-of-range bipartite endpoint."
  return (i,j)

private def matching (j : Json) : Except String Json := do
  let m ← j.getObjValAs? Nat "left"
  let n ← j.getObjValAs? Nat "right"
  let raw ← (← j.getObjVal? "edges").getArr?
  if m + n > 12 || raw.size > 64 then throw "Use at most 12 vertices in total and 64 edges."
  let es ← raw.toList.mapM (pair m n)
  let G := Bipartite.fromEdges m n es
  let r := Bipartite.matching G
  let left := (List.finRange m).filter fun i => Sum.inl i ∈ r.vertices
  let right := (List.finRange n).filter fun i => Sum.inr i ∈ r.vertices
  let cover := Json.mkObj [("left",toJson (left.map Fin.val)),("right",toJson (right.map Fin.val))]
  return ← result "matching" "residual tests" r.probes ((m+1)*(m+n+2)^3)
    (Bipartite.check G r.edges r.vertices)
    [("pairs",toJson (Bipartite.pairs r.edges)),("size",toJson r.edges.card),
     ("cover",cover)]

private def assignment (j : Json) : Except String Json := do
  let rows ← j.getObjValAs? (List (List Int)) "costs"
  if rows.length > 10 then throw "Use at most 10 rows."
  if h : ∀ row ∈ rows, row.length = rows.length then
    let P := Assignment.fromRows rows h
    let r := Assignment.hungarian P
    let s := r.state
    let (ys,zs) := Assignment.labelNames s.y
    return ← result "hungarian" "column slack inspections" (Assignment.scans r.events) (rows.length ^ 3)
      (Assignment.check P s.M.edges s.y)
      [("pairs",toJson (Bipartite.pairs s.M.edges)),("cost",toJson (Assignment.primal P s.M.edges)),
       ("rowLabels",toJson ys),("columnLabels",toJson zs),("dual",toJson (Assignment.dual P s.y))]
  else throw "Expected a square cost matrix."

private def dispatch (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "algorithm" with
  | "edmonds-karp" => flow j
  | "matching" => matching j
  | "hungarian" => assignment j
  | _ => throw "Expected edmonds-karp, matching or hungarian."

private def failure (msg : String) : Json × Bool :=
  (Json.mkObj [("status",toJson "invalid"),("error",toJson msg)],false)

private def one (j : Json) : Json × Bool :=
  match dispatch j with
  | .error msg => failure msg
  | .ok answer => (answer,true)

def main : IO UInt32 := do
  let (output,ok) := match ← JsonInput.read with
    | .error msg => failure msg
    | .ok (.arr requests) =>
      if requests.size > 32 then failure "Use at most 32 requests."
      else
        let results := requests.map one
        (Json.arr (results.map Prod.fst), results.all Prod.snd)
    | .ok j => one j
  IO.println output.compress
  return if ok then 0 else 2
