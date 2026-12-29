import CLRSLean.FourthEdition.Chapter_32.Section_32_4_Knuth_Morris_Pratt

/-!
# KMP with one stored failure table

The matcher passes the already charged prefix computation into a scan
that stores a processed character count. Each fallback traverses one
failure link. No prefix of the consumed text is copied or inspected.

The counters measure preprocessing and scan control steps. They exclude list
length traversals (including repeated pattern lengths), indexing, appends,
allocation, symbol equality internals and output construction for nonempty
patterns. For an empty pattern, the scan charge counts all n+1 outputs.
-/

namespace CLRS.Chapter32.KMPExecution

variable {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] [Inhabited α]

structure Result where
  positions : List Nat
  preparation : Nat
  matching : Nat
  deriving Repr, DecidableEq

def scan (P : Text α) (π : List Nat) (m : Nat)
    (hinv : ∀ i, π.getD i 0 < i + 1) : Nat → Nat → Text α → List Nat × Nat
  | processed, q, [] => (if q == m then [processed - m] else [], 0)
  | processed, q, c :: rest =>
      let step := kmpStepWithCost P π q c hinv
      let tail := scan P π m hinv (processed + 1) step.1 rest
      (if q == m then (processed - m) :: tail.1 else tail.1, step.2 + tail.2)

omit [BEq α] [LawfulBEq α] in
theorem scan_refines (P : Text α) (π : List Nat) (m : Nat)
    (hinv : ∀ i, π.getD i 0 < i + 1) (scanned : Text α) (q : Nat) (T : Text α) :
    let reference := kmpScanWithCost P π m scanned q hinv T
    scan P π m hinv scanned.length q T = (reference.1, reference.2.1) := by
  induction T generalizing scanned q with
  | nil => rfl
  | cons c rest ih =>
      simp only [scan, kmpScanWithCost]
      have h := ih (scanned ++ [c]) (kmpStepWithCost P π q c hinv).1
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at h
      rw [h]

def execute (P T : Text α) : Result :=
  let table := computePrefixFunctionWithCost P
  if P.length = 0 then ⟨List.range (T.length + 1), table.2, T.length + 1⟩
  else
    have h : ∀ i, table.1.getD i 0 < i + 1 := by
      rw [show table.1 = _ from computePrefixFunctionWithCost_result P]
      exact computePrefixFunction_inv P
    let r := scan P table.1 P.length h 0 0 T
    ⟨r.1, table.2, r.2⟩

theorem execute_refines (P T : Text α) :
    let r := execute P T
    (r.positions, r.matching) = kmpMatcherWithCost P T ∧
    r.preparation = (computePrefixFunctionWithCost P).2 := by
  dsimp only [execute, kmpMatcherWithCost]
  split
  · exact ⟨rfl, rfl⟩
  · refine ⟨?_, rfl⟩
    have hs (π : List Nat) (hπ : π = computePrefixFunction P)
        (hinv : ∀ i, π.getD i 0 < i + 1) :
        scan P π P.length hinv 0 0 T =
          let r := kmpScanWithCost P (computePrefixFunction P) P.length [] 0
            (computePrefixFunction_inv P) T
          (r.1, r.2.1) := by
      subst π
      exact scan_refines P _ _ hinv [] 0 T
    exact hs _ (computePrefixFunctionWithCost_result P)
      (by rw [computePrefixFunctionWithCost_result]; exact computePrefixFunction_inv P)

/-- The scan uses the table whose construction contributes to this bound. -/
theorem execute_correct (P T : Text α) :
    let r := execute P T
    r.positions = naiveMatcher T P ∧
    r.preparation + r.matching ≤ 2 * P.length + 2 * T.length + 1 := by
  obtain ⟨hr, hp⟩ := execute_refines P T
  exact ⟨(congrArg Prod.fst hr).trans ((kmpMatcherWithCost_result P T).trans
    (kmpMatcher_correct P T)), by
      rw [hp, show (execute P T).matching = _ from congrArg Prod.snd hr]
      exact kmpTotalCost_le P T⟩

end CLRS.Chapter32.KMPExecution
