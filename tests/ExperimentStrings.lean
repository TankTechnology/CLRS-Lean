import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.Strings

/-! # Ordered search results, overlapping matches and charged executions -/

open CLRS.Experiments.Strings

#assert_axioms CLRS.Experiments.Strings.naive_correct
#assert_axioms CLRS.Experiments.Strings.naive_count
#assert_axioms CLRS.Experiments.Strings.rabinKarp_correct
#assert_axioms CLRS.Experiments.Strings.rabinKarp_work
#assert_axioms CLRS.Experiments.Strings.dfa_correct
#assert_axioms CLRS.Experiments.Strings.dfa_work
#assert_axioms CLRS.Experiments.Strings.kmp_correct
#assert_axioms CLRS.Experiments.Strings.kmp_erase
#assert_axioms CLRS.Experiments.Strings.kmp_work
#assert_axioms CLRS.Experiments.Strings.kmp_state
#assert_axioms CLRS.Experiments.Strings.kmp_charges
#assert_axioms CLRS.Experiments.Strings.suffixSearch_correct
#assert_axioms CLRS.Experiments.Strings.suffixSearch_work
#assert_axioms CLRS.Experiments.Strings.report_work_le
#assert_axioms CLRS.Experiments.Strings.agree

example : CLRS.Experiments.Strings.naive [1,2,1,2,1] [1,2,1] = ([0,2],7) ∧
    naive [0,0,0,0] [0,0] = ([0,1,2],6) ∧ naive [1] [1,2] = ([],0) := by native_decide

-- All three windows hash to 1. Confirmation rejects positions 0 and 2.
example : let r := CLRS.Experiments.Strings.rabinKarp [4,1,4] [1] 10 3
    CLRS.Chapter32.hash 10 3 id [4] = CLRS.Chapter32.hash 10 3 id [1] ∧
    r.positions = [1] ∧ r.scanCharges = 6 ∧ r.slides = 2 := by native_decide

example : let r := CLRS.Experiments.Strings.dfa [1,2,1,2,1] [1,2,1]
    r.positions = [0,2] ∧ r.cells = 8 ∧ r.transitions = 5 := by native_decide

example : let r := CLRS.Experiments.Strings.kmp [1,2,1,2,1] [1,2,1]
    r.table = [0,0,1] ∧ r.output = ⟨[0,2],2,5⟩ ∧
    r.boundaries.map Boundary.state = [0,1,2,3,2,3] := by native_decide

example : let r := kmp [1,1,1,2,1,1,1,3] [1,1,1,3]
    r.boundaries.map Boundary.charge = [1,1,1,4,1,1,1,1,0] ∧
    r.output.positions = [4] := by native_decide

example : let r := CLRS.Experiments.Strings.suffixSearch [2,2,2] [2]
    r.positions = [0,1,2] ∧ r.sortWork = 8 ∧ r.copies = 3 ∧ r.sortComparisons = 3 ∧
    (suffixSearch [2,2] []).positions = [0,1,2] ∧ (suffixSearch [] []).work = 1 := by native_decide

private def wordsUpTo : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let xs := wordsUpTo n
    [] :: (xs.map (0 :: ·) ++ xs.map (1 :: ·))

-- A direct check of all 465 binary text/pattern pairs through lengths 4 and 3.
-- The modulus-one hash collides at every shift.
example : (wordsUpTo 4).all fun t => (wordsUpTo 3).all fun p =>
    let expected := (List.range (t.length+1)).filter fun i => (t.drop i).take p.length == p
    (naive t p).1 == expected && (rabinKarp t p 2 1).positions == expected &&
      (dfa t p).positions == expected && (kmp t p).output.positions == expected &&
      (suffixSearch t p).positions == expected := by native_decide
