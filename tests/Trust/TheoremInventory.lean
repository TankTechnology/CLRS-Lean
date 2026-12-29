import CLRSLean.FourthEdition
import Lean.DeclarationRange

/-!
# Compiled fourth-edition theorem inventory

The inventory uses five unquoted comma-free fields. The repository checker
validates its schema, section ownership and totals. Check each public theorem
against its compiled declaration here. The type hash is a drift detector for
the pinned Lean toolchain. A change calls for review of the statement.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/clrs-theorems.csv"
  let mut seen : NameSet := {}
  for line in rows[1:] do
    let [sectionNo, decl, source, pos, signature] := line.splitOn ","
      | throwError "Malformed theorem row: {line}"
    let name := decl.toName
    if seen.contains name then throwError "Duplicate theorem: {decl}"
    seen := seen.insert name
    let some (.thmInfo info) := env.find? name
      | throwError "Section {sectionNo}: no public theorem {decl} in the fourth edition"
    let some idx := env.getModuleIdxFor? name
      | throwError "Missing source module for {decl}"
    let some ranges ← findDeclarationRanges? name
      | throwError "No source location for {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    let start := ranges.selectionRange.pos.line
    if actual != source.toName || some start != pos.toNat? then
      logError m!"{decl}: expected {source}:{pos}, found {actual}:{start}"
    if signature.toNat? != some info.type.hash.toNat then
      logError m!"{decl}: statement changed (expected {signature}, found {info.type.hash})"
  if seen.isEmpty then throwError "The theorem inventory is empty"
  logInfo m!"Checked {rows.size - 1} named fourth-edition theorems"
