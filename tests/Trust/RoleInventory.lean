import CLRSLean.FourthEdition
import Lean

/-!
# Review ownership and compiled signatures

The metadata gate checks the unquoted fields, role assignments and exact
inventory union. Check the defining module and type hash in the imported
environment for both selected and supplemental declarations.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let rows ← IO.FS.lines "docs/audits/theorem-roles.csv"
  let mut seen : NameSet := {}
  for row in rows[1:] do
    let [_, _, _, decl, owner, signature, _, _, _] := row.splitOn ","
      | throwError "Malformed review decision: {row}"
    let name := decl.toName
    if seen.contains name then throwError "Duplicate decision: {name}"
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing declaration: {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner: {name}"
    let actual := env.header.moduleNames[idx.toNat]!
    if actual != owner.toName || signature.toNat? != some info.type.hash.toNat then
      logError m!"Reopen {name}: found {actual}, signature {info.type.hash}"
  if seen.isEmpty then throwError "Empty review ledger"
  logInfo m!"Checked {rows.size - 1} compiled review signatures and owners"
