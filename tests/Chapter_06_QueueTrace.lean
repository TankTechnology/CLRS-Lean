import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_06

open CLRS.Chapter06 CLRS.Chapter06.QueueTrace

#assert_axioms step_erase
#assert_axioms step_correct
#assert_axioms CLRS.Chapter06.QueueTrace.run_correct
#assert_axioms CLRS.Chapter06.QueueTrace.failure
#assert_axioms step_bound
#assert_axioms run_erase

private def start : State := ⟨[91,92],0⟩
private def requests : List Command :=
  [.extract, .insert 9, .insert 4, .insert 9, .increase 1 9, .increase 2 3,
    .maximum, .delete 1, .delete 2, .extract, .extract, .extract]

private theorem validStart : start.Valid := by
  exact ⟨by decide, fun hi _ => (Nat.not_lt_zero _ hi).elim,
    fun hi _ => (Nat.not_lt_zero _ hi).elim⟩

example (n : Nat) : let r := run start (requests.take n)
    Matches start (requests.take n) r.steps r.finalState ∧ r.finalState.Valid ∧
      r.upFrames + r.downFrames ≤ allowance start (requests.take n) :=
  CLRS.Chapter06.QueueTrace.run_correct validStart _

example : (run start requests).steps.map (fun r => r.result.reply) =
    [.failed, .changed, .changed, .changed, .changed, .failed, .key 9, .key 9,
      .failed, .key 9, .key 9, .failed] := by decide +kernel

example : let s := (run start (requests.take 8)).finalState
    s.size = 2 ∧ s.active = [9,9] ∧ s.cells.drop 3 = [91,92] := by decide +kernel

example : let r := run start requests
    r.finalState.size = 0 ∧ r.finalState.cells = [9,9,9,91,92] ∧
      0 < r.upFrames ∧ 0 < r.downFrames := by decide +kernel

example : step ⟨[5,91,92],1⟩ (.increase 0 4) = failed ⟨[5,91,92],1⟩ := by decide
