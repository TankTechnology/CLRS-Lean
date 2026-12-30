import CLRSLean.Experiments.Dictionary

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

/-- Limit depth and reject exponent expansion before the general JSON parser
sees the input. All numeric arguments in this interface are unsigned integers. -/
private def checkShape (s : String) : Except String Unit := do
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  for c in s.toSlice do
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c == '"' then quoted := true
    else if c == '[' || c == '{' then
      depth := depth + 1
      if depth > 3 then throw "Input nesting exceeds three levels."
    else if c == ']' || c == '}' then depth := depth - 1
    else if c == 'e' || c == 'E' || c == '.' || c == '-' then
      throw "Use unsigned decimal integers without exponents."

private def dispatch (input : ByteArray) : Except String Json := do
  if input.size > 4096 then throw "Request exceeds 4096 bytes."
  let some text := String.fromUTF8? input | throw "Expected UTF-8 input."
  checkShape text
  let j ← Json.parse text
  let name ← j.getObjValAs? String "algorithm"
  let out ← sample name j
  return Json.mkObj [("algorithm", toJson name), ("status", toJson "ok"), ("sample", toJson out)]

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut input := ByteArray.empty
  while input.size ≤ 4096 do
    let chunk ← stdin.read (4097 - input.size).toUSize
    if chunk.isEmpty then break
    input := input ++ chunk
  match dispatch input with
  | .ok output =>
    IO.println output.compress
    return 0
  | .error reason =>
    IO.println (Json.mkObj [("status", toJson "invalid"), ("error", toJson reason)]).compress
    return 2
