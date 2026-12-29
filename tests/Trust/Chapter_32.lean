import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_32

/-! # Chapter 32 flagship trust surface -/

#check CLRS.Chapter32.rabinKarpRollingMatches_correct
#check CLRS.Chapter32.kmpTotalCost_le
#check CLRS.Chapter32.suffixArrayFast_work_isBigO_nlogn

#assert_axioms CLRS.Chapter32.rabinKarpRollingMatches_correct
#assert_axioms CLRS.Chapter32.kmpTotalCost_le
#assert_axioms CLRS.Chapter32.suffixArrayFast_work_isBigO_nlogn

example : CLRS.Chapter32.naiveMatcher ([0, 1, 0, 1] : List Nat) [0, 1] = [0, 2] := by
  decide

#assert_axioms CLRS.Chapter32.RKExecution.execute_correct
#assert_axioms CLRS.Chapter32.RKExecution.execute_chargedWork
#assert_axioms CLRS.Chapter32.DFAExecution.execute_correct
#assert_axioms CLRS.Chapter32.DFAExecution.execute_transitions

#assert_axioms CLRS.Chapter32.KMPExecution.execute_correct
#assert_axioms CLRS.Chapter32.kmpMatcher_correct

example {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] [Inhabited α]
    (P T : CLRS.Chapter32.Text α) :
    let r := CLRS.Chapter32.KMPExecution.execute P T
    r.positions = CLRS.Chapter32.naiveMatcher T P ∧
    r.preparation + r.matching ≤ 2 * P.length + 2 * T.length + 1 :=
  CLRS.Chapter32.KMPExecution.execute_correct P T
