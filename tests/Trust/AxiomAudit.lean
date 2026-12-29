import CLRSLean.Audit.Axioms

/-!
# Native axiom audit command tests

The positive cases cover a theorem with no axioms and each axiom admitted by
the CLRS-Lean v1 trust policy.
-/

#assert_axioms Nat.add_comm
#assert_axioms propext
#assert_axioms Classical.choice
#assert_axioms Quot.sound

/--
error: Lean.ofReduceBool depends on unexpected axioms: Lean.ofReduceBool, Lean.trustCompiler
-/
#guard_msgs in
#assert_axioms Lean.ofReduceBool

/-- error: Fixture: sorryAx depends on unexpected axioms: sorryAx -/
#guard_msgs in
run_cmd do
  let decl ← Lean.getConstInfo ``sorryAx
  discard <| CLRSLean.Audit.checkTheorems `Fixture #[decl]

-- Exercise the same scan as the full gate with a private, indirect dependency
-- outside the project's usual declaration namespace.
set_option linter.deprecated false in
private theorem untrustedProof : True := Lean.trustCompiler

private theorem indirect : True := untrustedProof

/--
error: Fixture: _private.tests.Trust.AxiomAudit.0.indirect depends on unexpected axioms: Lean.trustCompiler
-/
#guard_msgs in
run_cmd do
  let decl ← Lean.getConstInfo ``indirect
  discard <| CLRSLean.Audit.checkTheorems `Fixture #[decl]

theorem nativeFixture : 1 + 1 = 2 := by native_decide

/--
error: Fixture: nativeFixture depends on unexpected axioms: nativeFixture._native.native_decide.ax_1_1
-/
#guard_msgs in
run_cmd do
  let decl ← Lean.getConstInfo ``nativeFixture
  discard <| CLRSLean.Audit.checkTheorems `Fixture #[decl]

/-- error: Expected 2 project modules, found 1 -/
#guard_msgs in
#assert_project_axioms 2
