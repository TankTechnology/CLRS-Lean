import CLRSLean.Experiments.JsonInput
import CLRSLean.Experiments.Matrix

/-! # Local square matrix runner for exact arithmetic on small inputs -/

open Lean (Json toJson)
open CLRS.Experiments.Linear

private def entry (j : Json) : Except String Int := do
  let v ← j.getInt?
  if v.natAbs > 1000000 then throw "Entry outside the range ±1000000."
  return v

private def vector (j : Json) (n : Nat) : Except String (List Int) := do
  let row ← j.getArr?
  if row.size != n then throw s!"Expected exactly {n} entries."
  row.toList.mapM entry

private def square (j : Json) (n : Nat) : Except String (Square n ℤ) := do
  let data ← j.getArr?
  if data.size != n then throw s!"Expected exactly {n} rows."
  return ofRows n (← data.toList.mapM (fun r => vector r n))

private def rationalRows {n : Nat} (a : Square n ℚ) : Json :=
  toJson ((rows a).map fun xs => xs.map toString)

private def fieldUnit := toJson "pivot tests and field operations"

private def dispatch (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "algorithm"
  for (k, _) in (← j.getObj?).toList do
    if k != "algorithm" && k != "a" && (k != "b" || name == "inverse") then
      throw s!"Unexpected field '{k}'."
  let raw ← j.getObjVal? "a"
  let n := (← raw.getArr?).size
  if n > 4 then throw "At most four rows are allowed."
  let a ← square raw n
  let q : Square n ℚ := fun i k => (a i k : ℚ)
  let result := fun (ok : Bool) (fields : List (String × Json)) =>
    Json.mkObj (("algorithm",toJson name) :: ("status",toJson (if ok then "ok" else "singular")) ::
      ("n",toJson n) :: fields)
  match name with
  | "classical-product" | "strassen" =>
    let b ← square (← j.getObjVal? "b") n
    let r := if name == "strassen" then strassen a b else classical a b
    let side := if n = 0 then 0 else CLRS.Chapter04.MatrixExecution.paddedSize n
    return result true [("value",toJson (rows r.value)), ("work",toJson r.work),
      ("unit", toJson "scalar operations"), ("copies",toJson r.copies), ("paddedSide",toJson side)]
  | "lup" =>
    let b ← vector (← j.getObjVal? "b") n
    let r := lup q (fun i => (b.getD i.val 0 : ℚ))
    let pivots := r.pivots.map fun e => Json.mkObj [
      ("column",toJson (e.column.map toString)), ("row",toJson e.row),
      ("comparisons",toJson e.comparisons), ("elimination",toJson e.elimination),
      ("assembly",toJson e.assembly)]
    let fields := [("work",toJson r.work), ("unit",fieldUnit), ("bound",toJson (4*n^3 + 2*n^2)),
      ("factorWork",toJson r.factorWork), ("solveWork",toJson r.solveWork), ("pivots",toJson pivots)]
    match r.output with
    | none => return result false fields
    | some (f,x) =>
      return result true (fields ++ [("value",toJson ((List.ofFn x).map toString)),
        ("permutation",toJson (List.ofFn fun i => (f.perm i).val)),
        ("lower",rationalRows f.lower), ("upper",rationalRows f.upper)])
  | "inverse" =>
    let r := inverse q
    return result r.1.isSome [("value",(r.1.map rationalRows).getD Json.null), ("unit",fieldUnit),
      ("work",toJson r.2), ("bound",toJson (6*n^3))]
  | _ => throw "Choose classical-product, strassen, lup or inverse."

def main : IO UInt32 := do
  match (← CLRS.Experiments.JsonInput.read).bind dispatch with
  | .ok output =>
    IO.println output.compress
    return 0
  | .error e =>
    IO.println (Json.mkObj [("status",toJson "invalid"), ("error",toJson e)]).compress
    return 2
