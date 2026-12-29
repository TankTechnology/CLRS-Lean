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

-- §32.1 The naive string-matching algorithm
#assert_axioms CLRS.Chapter32.naiveMatcher_sound
open CLRS.Chapter32 in
example {α : Type} [BEq α] [DecidableEq α] (T P : Text α) :
    ∀ s ∈ naiveMatcher T P, matchesAt T P s = true :=
  CLRS.Chapter32.naiveMatcher_sound T P

#assert_axioms CLRS.Chapter32.naiveMatcher_complete
open CLRS.Chapter32 in
example {α : Type} [BEq α] [DecidableEq α] (T P : Text α) (s : ℕ) :
    matchesAt T P s = true → s ∈ naiveMatcher T P :=
  CLRS.Chapter32.naiveMatcher_complete T P s

-- §32.2 The Rabin–Karp algorithm
open CLRS.Chapter32 in
example {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] [Inhabited α]
    (T P : Text α) (d q : ℕ) (val : α → ℕ) :
    0 < q →
      (RKExecution.execute T P d q val).positions =
        naiveMatcher T P :=
  CLRS.Chapter32.RKExecution.execute_correct T P d q val

open CLRS.Chapter32 in
example {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] [Inhabited α]
    (T P : Text α) (d q : ℕ) (val : α → ℕ) :
    0 < List.length P →
      List.length P ≤ List.length T →
        RKExecution.chargedWork
            (RKExecution.execute T P d q val) =
          6 * List.length P + 7 * (List.length T - List.length P) +
            (rabinKarpRolling T P d q val).2 :=
  CLRS.Chapter32.RKExecution.execute_chargedWork T P d q val

-- §32.3 String matching with finite automata
open CLRS.Chapter32 in
example {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] (alphabet : List α)
    (P T : Text α) :
    (∀ c ∈ T, c ∈ alphabet) →
      (DFAExecution.execute alphabet P T).positions =
        naiveMatcher T P :=
  CLRS.Chapter32.DFAExecution.execute_correct alphabet P T

open CLRS.Chapter32 in
example {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] (alphabet : List α)
    (P T : Text α) :
    (DFAExecution.execute alphabet P T).transitions = List.length T :=
  CLRS.Chapter32.DFAExecution.execute_transitions alphabet P T

-- §32.5 Suffix arrays
#assert_axioms CLRS.Chapter32.suffixArrayRange_mem_iff
open CLRS.Chapter32 in
example {α : Type} [LinearOrder α] (t p : Text α) (i : ℕ) :
    i ∈ suffixArrayRange t p ↔
      i < List.length t ∧ isPrefix p (suffixAt t i) :=
  CLRS.Chapter32.suffixArrayRange_mem_iff t p i

-- §32.3
#assert_axioms CLRS.Chapter32.deltaStar_eq_suffixLen
example :
    ∀ {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] (P : CLRS.Chapter32.Text α) (q : ℕ)
      (T : CLRS.Chapter32.Text α),
      q ≤ List.length P → CLRS.Chapter32.deltaStar P q T = CLRS.Chapter32.suffixLen P (List.take q P ++ T) :=
  CLRS.Chapter32.deltaStar_eq_suffixLen

-- §32.4
#assert_axioms CLRS.Chapter32.computePrefixFunction_correct
example :
    ∀ {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] [Inhabited α]
      (P : CLRS.Chapter32.Text α),
      ∀ i < List.length P,
        (CLRS.Chapter32.computePrefixFunction P).getD i 0 = CLRS.Chapter32.prefixLen P (i + 1) :=
  CLRS.Chapter32.computePrefixFunction_correct

-- §32.5
#assert_axioms CLRS.Chapter32.suffixArrayQueryWork_le
example :
    ∀ {α : Type} [LinearOrder α] (t p : CLRS.Chapter32.Text α),
      CLRS.Chapter32.suffixArrayQueryWork t p ≤ 2 * (List.length p + 1) * (Nat.log 2 (List.length t) + 2) :=
  CLRS.Chapter32.suffixArrayQueryWork_le

-- §32.5
#assert_axioms CLRS.Chapter32.SuffixIndex.query_spec
example :
    ∀ {α : Type} [LinearOrder α] (t p : CLRS.Chapter32.Text α),
      have r := CLRS.Chapter32.SuffixIndex.query (CLRS.Chapter32.SuffixIndex.build t) p;
      r.hits = CLRS.Chapter32.suffixArrayRange t p ∧
        r.trace.length + CLRS.Chapter32.SuffixIndex.comparisons r.trace ≤
            CLRS.Chapter32.suffixArrayQueryWork t p ∧
          ∀ e ∈ r.trace, e.slot < List.length t :=
  CLRS.Chapter32.SuffixIndex.query_spec

-- §32.5
#assert_axioms CLRS.Chapter32.SuffixIndex.batch_work
example :
    ∀ {α : Type} [LinearOrder α] (t : CLRS.Chapter32.Text α) (ps : List (CLRS.Chapter32.Text α)),
      (CLRS.Chapter32.SuffixIndex.batch t ps).1 +
          (List.map CLRS.Chapter32.SuffixIndex.Answer.work (CLRS.Chapter32.SuffixIndex.batch t ps).2).sum ≤
        List.length t * (Nat.log 2 (List.length t) + 1) +
          (List.map
              (fun p =>
                2 * (List.length p + 1) * (Nat.log 2 (List.length t) + 2) +
                  (CLRS.Chapter32.suffixArrayRange t p).length)
              ps).sum :=
  CLRS.Chapter32.SuffixIndex.batch_work
