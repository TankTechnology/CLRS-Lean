import CLRSLean.FourthEdition
import Lean

/-!
# Review signals for the public theorem inventory and supplemental chapter checks

The input is a list of names in stable order. HashMap uses expression equality
after hashing, so a hash collision cannot create a repeated-statement signal.
Only the outer relation after the top-level binders is inspected. Unfolding
identical operands often identifies useful interface laws or definitions.
These tests do not establish the truth or adequacy of an informal claim.
-/

open Lean Meta Elab Command

private def relationHeads : List Name :=
  [`LE.le, `GE.ge, `Eq, `Iff, `CLRS.Chapter03.isBigO, `CLRS.Chapter03.isBigTheta,
    `CLRS.Chapter03.isBigOmega, `Asymptotics.IsBigO, `Asymptotics.IsTheta]

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let some input ← IO.getEnv "CLRS_AUDIT_INPUT" | throwError "Use scripts/check_semantics.py"
  let some output ← IO.getEnv "CLRS_AUDIT_OUTPUT" | throwError "Missing audit output path"
  let names ← IO.FS.lines input
  let env ← getEnv
  let out ← IO.FS.Handle.mk output .write
  let mut seen : Std.HashMap Expr String := {}
  for decl in names do
    let name := decl.toName
    let some info := env.find? name | throwError "Unknown declaration {decl}"
    let kind := if info.isTheorem then "theorem" else "definition"
    let some idx := env.getModuleIdxFor? name | throwError "Missing module for {decl}"
    let source := env.header.moduleNames[idx.toNat]!
    let first := (seen[info.type]?).getD ""
    if first.isEmpty && info.isTheorem then seen := seen.insert info.type decl
    forallTelescope info.type fun xs body => do
      let head := body.getAppFn.constName?.getD .anonymous
      let args := body.getAppArgs
      let mut status := "other"
      if relationHeads.contains head && args.size ≥ 2 then
        let lhs := args[args.size - 2]!
        let rhs := args[args.size - 1]!
        status ← try
          if ← isDefEq lhs rhs then pure "defeq" else pure "distinct"
        catch e => throwError "Could not inspect {decl}: {e.toMessageData}"
      let mut hyps := 0
      for x in xs do
        if ← isProp (← inferType x) then hyps := hyps + 1
      out.putStrLn s!"{decl}\t{source}\t{head}\t{status}\t{hyps}\t{first}\t{kind}"
