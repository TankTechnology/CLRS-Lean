import CLRSLean.Experiments.Dictionary
import CLRSLean.Experiments.Lloyd
import CLRSLean.Experiments.JsonInput
import CLRSLean.Experiments.QuickTape

/-!
# Run an experiment on a local input

The command accepts one bounded JSON object on standard input. It calls the
same sample constructors as the reader. Input parsing and JSON rendering are
outside the algorithm proofs. See docs/experiments/inputs.md for examples.
-/

open Lean (Json toJson)
open CLRS.Experiments

private def number (j : Json) (limit := 1000000) : Except String Nat := do
  let n ← j.getNat?
  if n > limit then throw s!"Expected a natural number at most {limit}."
  return n

private def array (j : Json) (field : String) (limit : Nat) : Except String (List Json) := do
  let xs ← (← j.getObjVal? field).getArr?
  if xs.size > limit then throw s!"At most {limit} entries are allowed in {field}."
  return xs.toList

private def values (j : Json) (field := "values") : Except String (List Nat) := do
  (← array j field 64).mapM fun x => number x

private def checkFields (j : Json) (fields : List String) : Except String Unit := do
  for (k, _) in (← j.getObj?).toList do
    if k != "algorithm" && !fields.contains k then throw s!"Unexpected field '{k}'."

private def varied (j : Json) : Except String Bool := do
  match ← j.getObjValAs? String "schedule" with
  | "first" => return false
  | "varied" => return true
  | _ => throw "Choose first or varied for schedule."

private def quickTape (j : Json) : Except String Replay.Sample := do
  checkFields j ["values", "schedule", "words"]
  let xs ← values j
  let a := xs.toArray
  let n := a.size
  let maxWord := QuickTape.capacity n - 1
  let raw ← (← array j "words" 256).mapM fun w => number w maxWord
  match h : QuickTape.sample a raw with
  | none =>
    throw s!"Insufficient tape. Supply at least {n-1} words below {QuickTape.cutoff n}."
  | some out =>
    let r := out.result
    let count := out.events.length
    let metric := Replay.upper r.comparisons (n * (n-1) / 2)
      "key comparisons" "n(n − 1) / 2" (by
        have hc : 2 * r.comparisons + n ≤ n * n := (QuickTape.sample_correct h).1.comparisons
        rw [Nat.mul_sub, Nat.mul_one]
        omega)
    return ⟨"Fixed-width tape", Replay.values xs,
      s!"{Replay.values r.array.toList} · {r.swaps} swaps · {count} pivots",
      Replay.drawFrames out.events, metric⟩

private def stackCommand (j : Json) : Except String (CLRS.Chapter17.StackExecution.Command Nat) := do
  match ← j.getArr? with
  | #[.str "push", x] => return .push (← number x)
  | #[.str "pop"] => return .pop
  | #[.str "multipop", n] => return .multiPop (← number n)
  | _ => throw "Expected push(x), pop() or multipop(n) as an array."

private def queueCommand (j : Json) : Except String CLRS.Chapter06.QueueTrace.Command := do
  match ← j.getArr? with
  | #[.str "insert", x] => return .insert (← number x)
  | #[.str "maximum"] => return .maximum
  | #[.str "extract"] => return .extract
  | #[.str "increase", i, x] => return .increase (← number i) (← number x)
  | #[.str "delete", i] => return .delete (← number i)
  | _ => throw "Expected insert(x), maximum(), extract(), increase(i,x) or delete(i) as an array."

private def dictionaryCommand (j : Json) : Except String Updates.Command := do
  match ← j.getArr? with
  | #[.str "insert", x] => return .insert (← number x)
  | #[.str "erase", x] => return .erase (← number x)
  | #[.str "contains", x] => return .contains (← number x)
  | _ => throw "Expected insert(x), erase(x) or contains(x) as an array."

private def coordinate (v : Json) : Except String ℚ := do
  let #[num, den] ← v.getArr? | throw "Use a pair of numerator and denominator."
  let a ← num.getInt?
  let b ← number den
  if b == 0 || a.natAbs > 1000000 then throw "Invalid rational coordinate."
  return (a : ℚ) / (b : ℚ)

private def sample (name : String) (j : Json) : Except String Replay.Sample := do
  match name with
  | "insertion-sort" | "merge-sort" | "heap-sort" | "rod-cutting" | "offline-cache" =>
    checkFields j ["values"]
    let xs ← values j
    let build := match name with
      | "insertion-sort" => Replay.insertion
      | "merge-sort" => Replay.merge
      | "heap-sort" => Replay.heap
      | "rod-cutting" => Replay.rod
      | _ => Replay.eviction
    return build "Custom input" xs
  | "quick-sort" =>
    if (← j.getObjValAs? String "schedule") == "tape" then return ← quickTape j
    checkFields j ["values", "schedule"]
    return Replay.quick "Custom input" (← values j) (← varied j)
  | "counting-sort" =>
    checkFields j ["values", "maxKey"]
    let xs ← values j
    let k ← number (← j.getObjVal? "maxKey") 63
    if h : ∀ x ∈ xs, x ≤ k then
      return Replay.counting "Custom input" xs k h
    throw "A key exceeds maxKey."
  | "select" =>
    checkFields j ["values", "rank"]
    return Replay.selection "Custom input" (← values j) (← number (← j.getObjVal? "rank"))
  | "randomized-select" =>
    checkFields j ["values", "rank", "schedule"]
    return Replay.randomSelect "Custom input" (← values j)
      (← number (← j.getObjVal? "rank")) (← varied j)
  | "kmeans" =>
    checkFields j ["points", "centers", "iterations"]
    let p ← (← array j "points" 64).mapM coordinate
    let c ← (← array j "centers" 16).mapM coordinate
    let m ← number (← j.getObjVal? "iterations") 32
    if h : 0 < c.length then return Replay.lloydSample "Custom input" p c h m
    throw "At least one center is required."
  | "lcs" =>
    checkFields j ["left", "right"]
    return Replay.lcs "Custom input" (← values j "left") (← values j "right")
  | "btree-search" =>
    checkFields j ["key"]
    return Replay.Tree.sample (← number (← j.getObjVal? "key"))
  | "stack" =>
    checkFields j ["commands"]
    return Replay.Stack.sample "Custom input" (← (← array j "commands" 32).mapM stackCommand)
  | "priority-queue" =>
    checkFields j ["commands"]
    return Replay.Queue.sample "Custom input" (← (← array j "commands" 32).mapM queueCommand)
  | "dictionary" =>
    checkFields j ["commands", "hash"]
    let ops ← (← array j "commands" 32).mapM dictionaryCommand
    match ← j.getObjValAs? String "hash" with
    | "collision" => return Replay.dictionaryCase "Custom input" "One shared bucket" (fun _ => 0) ops
    | "parity" =>
      return Replay.dictionaryCase "Custom input" "Hash by parity"
        (fun x => ⟨x % 2, Nat.mod_lt _ (by decide)⟩) ops
    | _ => throw "Choose collision or parity for hash."
  | _ => throw "Unknown experiment. See docs/experiments/inputs.md for supported algorithms."

private def dispatch (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "algorithm"
  let out ← sample name j
  return Json.mkObj [("algorithm", toJson name), ("status", toJson "ok"), ("sample", toJson out)]

def main : IO UInt32 := do
  match (← JsonInput.readBounded 4096 3).bind dispatch with
  | .ok output =>
    IO.println output.compress
    return 0
  | .error reason =>
    IO.println (Json.mkObj [("status", toJson "invalid"), ("error", toJson reason)]).compress
    return 2
