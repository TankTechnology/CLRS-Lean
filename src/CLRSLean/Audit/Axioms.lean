module

public meta import Mathlib.Util.AssertNoSorry

/-!
# CLRS-Lean Axiom Audit

The v1 trust gate checks both selected declarations and all theorems and
axiom declarations in project modules. Both commands enforce the same
allowlist of transitive axiom dependencies.
-/

public meta section

open Lean Elab Command

/-- The only axioms admitted by the CLRS-Lean v1 trust policy. -/
private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/-- Stable comma-separated rendering for an axiom diagnostic. -/
private def formatAxioms (names : Array Name) : String :=
  String.intercalate ", " (names.toList.map toString)

private def checkAxioms (name : Name) (context : String := "") : CommandElabM Unit := do
  let axioms ← Lean.collectAxioms name
  let unexpected :=
    (axioms.filter fun axiomName => !allowedAxioms.contains axiomName).qsort
      fun left right => (compare (toString left) (toString right)).isLT
  unless unexpected.isEmpty do
    throwError "{context}{name} depends on unexpected axioms: {formatAxioms unexpected}"

/--
Fail unless the named declaration's transitive axiom dependencies are all
admitted by the CLRS-Lean v1 trust policy.
-/
elab "#assert_axioms " n:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  checkAxioms name

/--
Check a module's constants by kind, including private and generated names.
An unused local axiom also fails the gate. Return the theorem count.
-/
def CLRSLean.Audit.checkTheorems (moduleName : Name)
    (constants : Array ConstantInfo) : CommandElabM Nat := do
  let mut total := 0
  for decl in constants do
    match decl with
    | .thmInfo _ => total := total + 1
    | .axiomInfo _ => pure ()
    | _ => continue
    checkAxioms decl.name s!"{moduleName}: "
  return total

/--
Audit every imported project module. The runner generates an ordinary Lean
file importing every source, including modules outside the library root's
import closure. Check its expected module count before accepting the scan.
-/
elab "#assert_project_axioms " expected:num : command => do
  let env ← getEnv
  let mut modules := 0
  let mut theorems := 0
  for h : idx in *...env.header.moduleData.size do
    let moduleName := env.header.moduleNames[idx]!
    unless (`CLRSLean).isPrefixOf moduleName do continue
    modules := modules + 1
    theorems := theorems +
      (← CLRSLean.Audit.checkTheorems moduleName env.header.moduleData[idx].constants)
  unless modules == expected.getNat do
    throwError "Expected {expected.getNat} project modules, found {modules}"
  if theorems == 0 then
    throwError "No project theorems were audited"
  logInfo m!"Axiom audit passed for {theorems} theorems in {modules} project modules"
