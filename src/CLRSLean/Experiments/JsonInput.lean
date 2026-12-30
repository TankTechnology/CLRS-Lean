import Lean.Data.Json

/-! # Bounded input for local Lean experiment runners -/

namespace CLRS.Experiments.JsonInput

/-- Reject exponents and long digit strings before conversion to arbitrary precision integers.
The JSON parser handles quoted strings and escapes. Decimal values reach
the per-request integer readers so one invalid field preserves valid siblings
in a batch. Exponents are rejected before expanding the power of ten. -/
def parse (input : ByteArray) (limit := 65536) (levels := 8) : Except String Lean.Json := do
  if input.size > limit then throw s!"Request exceeds {limit} bytes."
  let some s := String.fromUTF8? input | throw "Expected UTF-8 input."
  let mut depth := 0
  let mut digits := 0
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
      if depth > levels then throw s!"Input nesting exceeds {levels} levels."
    else if c == ']' || c == '}' then depth := depth - 1
    else if digits > 0 && (c == 'e' || c == 'E') then
      throw "Use decimal integers without exponents."
    if !quoted && c.isDigit then
      digits := digits + 1
      if digits > 32 then throw "Integer exceeds 32 decimal digits."
    else digits := 0
  Lean.Json.parse s

def readBounded (limit levels : Nat) : IO (Except String Lean.Json) := do
  let stream ← IO.getStdin
  let mut input := ByteArray.empty
  while input.size ≤ limit do
    let chunk ← stream.read (limit + 1 - input.size).toUSize
    if chunk.isEmpty then break
    input := input ++ chunk
  return parse input limit levels

def read : IO (Except String Lean.Json) := readBounded 65536 8

end CLRS.Experiments.JsonInput
