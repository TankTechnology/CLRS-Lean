import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.QuickTape

/-! # Executable and distributional checks for Chapter 7's finite-word driver -/

namespace ExperimentsQuickTape

open CLRS.Experiments CLRS.Experiments.QuickTape

#assert_axioms CLRS.Experiments.QuickTape.program_budget
#assert_axioms CLRS.Experiments.QuickTape.sort_sufficient
#assert_axioms CLRS.Experiments.QuickTape.sort_correct
#assert_axioms CLRS.Experiments.QuickTape.sort_erase
#assert_axioms CLRS.Experiments.QuickTape.sort_mean
#assert_axioms CLRS.Experiments.QuickTape.mean_by_key
#assert_axioms CLRS.Experiments.QuickTape.mean_distinct
#assert_axioms CLRS.Experiments.QuickTape.capacity_bounds
#assert_axioms CLRS.Experiments.QuickTape.sample_correct
#assert_axioms CLRS.Experiments.QuickTape.sample_erase
#assert_axioms CLRS.Experiments.QuickTape.sample_success
#assert_axioms CLRS.Experiments.QuickTape.sample_probability
#assert_axioms CLRS.Experiments.QuickTape.conditional_mean

-- Unused words are allowed. A pivot is consumed only at a nontrivial node.
example : (sample #[] []).isSome ∧ (sample #[9] []).isSome ∧
    (sample #[1,2,3] [1,5]).map Recorded.events = some [⟨3,1⟩] := by native_decide

-- Selecting the median would finish on one draw. The raw-word adapter
-- reserves the full budget first to avoid favoring such short branches.
example : (sort #[1,2,3] [1]).isSome ∧ (sort #[1,2,3] [0]).isNone ∧
    (sample #[1,2,3] [1,6]).isNone ∧ (sample #[1,2,3] [0,7]).isNone := by native_decide

example : (sample #[1,2,3] [7,0,6,5]).map (fun out =>
      (out.result.array,out.result.comparisons,out.result.swaps,out.events)) =
    some (#[1,2,3],3,5,[⟨3,0⟩,⟨2,1⟩]) := by native_decide

-- The left and right calls each need an offset. Reusing the tape in
-- both calls would select the same offset twice.
example : (sample #[3,4,1,2,5] [0,1,0,3]).map (fun out =>
      (out.result.array,out.events)) =
    some (#[1,2,3,4,5],[⟨5,0⟩,⟨2,1⟩,⟨2,0⟩]) := by native_decide

example : (sample #[7,7,7,7] [10,7,5]).map (fun out =>
      (out.result.comparisons,out.events.length)) = some (6,3) := by native_decide

-- Enumerate all 64 raw tapes independently of the symbolic mean.
-- Exactly 36 succeed, and their average is 8/3. Reducing all eight words
-- modulo three without rejection would instead give 21/8.
private def tapes : List (List Nat) :=
  (List.range 8).flatMap fun w => (List.range 8).map fun x => [w,x]

private def observed : List Nat :=
  tapes.filterMap fun ws => (sample #[1,2,3] ws).map fun out => out.result.comparisons

private def biased : List Nat :=
  tapes.filterMap fun ws => (sort #[1,2,3] ws).map fun out => out.result.comparisons

private def agrees (raw : List Nat) : Bool :=
  let a := #[1,2,3]
  match collect (cutoff a.size) (a.size-1) raw, sample a raw with
  | none, none => true
  | some ws, some out =>
    let r := recordDraws (schedule ws) 0 (CLRS.Chapter07.Indexed.program a.size a 0 a.size)
    decide (r.result = out.result ∧ r.events = out.events)
  | _,_ => false

example : observed.length = 36 ∧ observed.sum = 96 ∧
    biased.length = 64 ∧ biased.sum = 168 ∧ tapes.all agrees := by native_decide

end ExperimentsQuickTape
