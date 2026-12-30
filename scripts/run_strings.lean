import CLRSLean.Experiments.Strings
import CLRSLean.Experiments.JsonInput

/-! # String search on Unicode scalar values with zero-based offsets -/

open Lean (Json toJson)
open CLRS.Experiments.Strings

private def symbols (j : Json) (field : String) : Except String (List Nat) := do
  let s ← j.getObjValAs? String field
  if s.length > 256 then throw s!"At most 256 symbols are allowed in {field}."
  return s.toList.map Char.toNat

private def dispatch (j : Json) : Except String Json := do
  for (k, _) in (← j.getObj?).toList do
    if !(["algorithm", "text", "pattern"].contains k) then throw s!"Unexpected field '{k}'."
  let name ← j.getObjValAs? String "algorithm"
  let t ← symbols j "text"
  let p ← symbols j "pattern"
  let common := [("algorithm", toJson name), ("status", toJson "ok")]
  match name with
  | "kmp" =>
    let r := kmp t p
    return Json.mkObj (common ++ [("positions", toJson r.output.positions),
      ("preparation", toJson r.output.preparation), ("matching", toJson r.output.matching),
      ("unit", toJson "control steps"), ("bound", toJson (2*p.length + 2*t.length + 1)),
      ("table", toJson r.table), ("boundaries", toJson r.boundaries)])
  | "naive-search" =>
    let r := naive t p
    return Json.mkObj (common ++ [("positions", toJson r.1),
      ("preparation", toJson 0), ("matching", toJson r.2),
      ("unit", toJson "symbol comparisons"), ("bound", toJson ((t.length+1-p.length)*p.length))])
  | _ => throw "Choose kmp or naive-search."

def main : IO UInt32 := do
  let outcome := (← CLRS.Experiments.JsonInput.read).bind dispatch
  match outcome with
  | .ok output =>
    IO.println output.compress
    return 0
  | .error reason =>
    IO.println (Json.mkObj [("status", toJson "invalid"), ("error", toJson reason)]).compress
    return 2
