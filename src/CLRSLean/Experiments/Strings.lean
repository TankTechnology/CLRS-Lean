import CLRSLean.FourthEdition.Chapter_32
import CLRSLean.Experiments.Replay

/-!
# One occurrence contract for the five Chapter 32 algorithms

Positions count symbols from zero. The empty pattern has a match at every
boundary, including the one after the last symbol. All matches are reported
in increasing position order, including overlapping matches. Input conversion,
list traversal, indexing, allocation and presentation are outside the charges.
-/

namespace CLRS.Experiments.Strings

open Chapter32

/-- A match must fit. In particular, dropping beyond the end cannot create
a spurious empty-pattern match. -/
def Occurs (t p : List Nat) (i : Nat) : Prop :=
  i + p.length ≤ t.length ∧ (t.drop i).take p.length = p

theorem mem_iff (t p : List Nat) (i : Nat) :
    i ∈ naiveMatcher t p ↔ Occurs t p i := by
  rw [show i ∈ naiveMatcher t p ↔ matchesAt t p i = true from
    ⟨naiveMatcher_sound _ _ _, naiveMatcher_complete _ _ _⟩]
  simp [matchesAt, Occurs]

theorem increasing (t p : List Nat) : (naiveMatcher t p).Pairwise (· < ·) := by
  unfold naiveMatcher
  split
  · exact List.pairwise_lt_range
  · exact List.pairwise_lt_range.filter _

/-- Stop at the first mismatch, charging one comparison per symbol pair. -/
def probe : List Nat → List Nat → Bool × Nat
  | _, [] => (true, 0)
  | [], _ :: _ => (false, 0)
  | x :: xs, y :: ys =>
      if x = y then
        let r := probe xs ys
        (r.1, r.2 + 1)
      else (false, 1)

theorem probe_spec (t p : List Nat) :
    ((probe t p).1 = true ↔ t.take p.length = p) ∧ (probe t p).2 ≤ p.length := by
  induction p generalizing t with
  | nil => simp [probe]
  | cons y ys ih =>
    cases t with
    | nil => simp [probe]
    | cons x xs =>
      by_cases he : x = y
      · simp [probe, he, (ih xs).1, (ih xs).2]
      · simp [probe, he]

def scan (t p : List Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | i :: is =>
      let tail := scan t p is
      let r := if i + p.length ≤ t.length then probe (t.drop i) p else (false, 0)
      (if r.1 then i :: tail.1 else tail.1, r.2 + tail.2)

theorem scan_spec (t p is : List Nat) :
    (scan t p is).1 = is.filter (matchesAt t p) ∧
    (scan t p is).2 ≤ is.length * p.length := by
  induction is with
  | nil => simp [scan]
  | cons i is ih =>
    have hp := probe_spec (t.drop i) p
    have eq : (probe (t.drop i) p).1 = ((t.drop i).take p.length == p) := by
      rw [Bool.eq_iff_iff, hp.1, beq_iff_eq]
    by_cases fit : i + p.length ≤ t.length
    · simp only [scan, fit, if_true, List.filter_cons, matchesAt, eq, ih.1, List.length_cons,
        Nat.succ_mul]
      exact ⟨trivial, by omega⟩
    · simp only [scan, fit, if_false, List.filter_cons, matchesAt, ih.1, List.length_cons,
        Nat.succ_mul]
      exact ⟨trivial, by omega⟩

/-- Try every legal alignment. For an oversized pattern there are none. -/
def naive (t p : List Nat) : List Nat × Nat :=
  scan t p (List.range (t.length + 1 - p.length))

theorem naive_correct (t p : List Nat) : (naive t p).1 = naiveMatcher t p := by
  rw [naive, (scan_spec _ _ _).1]
  by_cases empty : p = []
  · subst p
    rw [naiveMatcher_empty]
    simp [List.filter_eq_self, matchesAt]
  by_cases long : t.length < p.length
  · rw [naiveMatcher_pattern_too_long _ _ long, Nat.sub_eq_zero_of_le long]
    rfl
  rw [show t.length + 1 - p.length = t.length - p.length + 1 by omega]
  simp [naiveMatcher, empty]

theorem naive_count (t p : List Nat) :
    (naive t p).2 ≤ (t.length + 1 - p.length) * p.length := by
  simpa [naive] using (scan_spec t p (List.range (t.length + 1 - p.length))).2

/-- Confirm every candidate selected by the rolling hash. -/
def rabinKarp (t p : List Nat) (base modulus : Nat) :=
  RKExecution.execute t p base modulus id

theorem rabinKarp_correct (t p : List Nat) (base modulus : Nat) (pos : 0 < modulus) :
    (rabinKarp t p base modulus).positions = naiveMatcher t p :=
  RKExecution.execute_correct _ _ _ _ _ pos

theorem rabinKarp_work (t p : List Nat) (base modulus : Nat)
    (hp : 0 < p.length) (ht : p.length ≤ t.length) :
    RKExecution.chargedWork (rabinKarp t p base modulus) =
      6 * p.length + 7 * (t.length - p.length) + (rabinKarpRolling t p base modulus id).2 :=
  RKExecution.execute_chargedWork _ _ _ _ _ hp ht

/-- Construct a table once from the symbols that can be queried. -/
def dfa (t p : List Nat) := DFAExecution.execute t.dedup p t

theorem dfa_correct (t p : List Nat) : (dfa t p).positions = naiveMatcher t p :=
  DFAExecution.execute_correct _ _ _ (by simp)

theorem dfa_work (t p : List Nat) :
    (dfa t p).cells = (p.length + 1) * t.dedup.length ∧
    (dfa t p).transitions = t.length :=
  ⟨DFAExecution.execute_cells _ _ _, DFAExecution.execute_transitions _ _ _⟩

structure SuffixRun where
  positions : List Nat
  construction : Nat
  probes : Nat
  characters : Nat
  copies : Nat
  sortComparisons : Nat
  sortWork : Nat
  deriving DecidableEq, Repr

def SuffixRun.work (r : SuffixRun) : Nat :=
  r.construction + r.probes + r.characters + r.copies + r.sortComparisons + r.sortWork

/-- The index omits position n, so report all boundaries directly for an
empty pattern. Otherwise use two binary searches followed by a measured
merge sort of the returned positions. -/
def suffixSearch (t p : List Nat) : SuffixRun :=
  if p = [] then ⟨List.range (t.length + 1),0,0,0,t.length+1,0,0⟩
  else
    let idx := SuffixIndex.build t
    let r := SuffixIndex.query idx p
    let ordered := Chapter02.mergeSortWithCost r.hits
    ⟨ordered.value, idx.buildComparisons, r.trace.length, SuffixIndex.comparisons r.trace,
      r.hits.length, ordered.comparisons, ordered.work⟩

theorem suffixSearch_correct (t p : List Nat) :
    (suffixSearch t p).positions = naiveMatcher t p := by
  unfold suffixSearch
  split
  · subst p
    exact (naiveMatcher_empty t).symm
  · rename_i nonempty
    let r := SuffixIndex.query (SuffixIndex.build t) p
    obtain ⟨sorted, perm⟩ := Chapter02.mergeSortWithCost_correct r.hits
    have unique : r.hits.Nodup := by
      rw [show r.hits = _ from (SuffixIndex.query_spec t p).1, suffixArrayRange]
      exact List.Nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
        ((suffixArrayFast_valid t).1.nodup_iff.mpr List.nodup_range)
    have strict := (List.sortedLE_iff_pairwise.mp sorted).and (perm.nodup_iff.mpr unique)
    refine List.Pairwise.eq_of_mem_iff
      (strict.imp (fun h => lt_of_le_of_ne h.1 h.2)) (increasing t p) ?_
    intro i
    rw [perm.mem_iff, SuffixIndex.query_mem_iff, isPrefix_iff_take_eq, suffixAt, mem_iff, Occurs]
    have hlen : 0 < p.length := List.length_pos_of_ne_nil nonempty
    constructor
    · rintro ⟨_, eq⟩
      have h := congrArg List.length eq
      simp only [List.length_take, List.length_drop] at h
      exact ⟨by omega, eq⟩
    · rintro ⟨_, eq⟩
      exact ⟨by omega, eq⟩

/-- Each output position incurs one leaf charge and at most one write
at each depth of the balanced recursion tree. -/
theorem report_work_le (n : Nat) : Chapter02.mergeSortWork n ≤ n * (Nat.clog 2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have pos := Nat.clog_pos (by decide : 1 < 2) (show 1 < n by omega)
      have lo := clog_two_floor_half_le_pred n hn
      have hi := clog_two_ceil_half_le_pred n hn
      rw [Chapter02.mergeSortWork_recurrence_nat _ hn]
      have l := (ih (n/2) (by omega)).trans
        (Nat.mul_le_mul_left _ (show Nat.clog 2 (n/2) + 1 ≤ Nat.clog 2 n by omega))
      have u := (ih ((n+1)/2) (by omega)).trans
        (Nat.mul_le_mul_left _ (show Nat.clog 2 ((n+1)/2) + 1 ≤ Nat.clog 2 n by omega))
      have h := Nat.add_le_add l u
      rw [← Nat.add_mul, show n / 2 + (n + 1) / 2 = n by omega] at h
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right h n
    · interval_cases n <;> simp

/-- Construction counts whole-suffix comparisons. Query work charges probes
and symbol comparisons. Reporting charges one copy per hit, then integer
comparisons and the merge-sort leaf/write budget. -/
theorem suffixSearch_work (t p : List Nat) :
    let r := suffixSearch t p
    let k := r.positions.length
    r.work ≤ t.length * (Nat.log 2 t.length + 1) +
      2 * (p.length + 1) * (Nat.log 2 t.length + 2) + k + 2 * (k * (Nat.clog 2 k + 1)) := by
  dsimp only [suffixSearch, SuffixRun.work]
  split
  · simp only [List.length_range]
    omega
  · let r := SuffixIndex.query (SuffixIndex.build t) p
    have cost := Chapter02.mergeSortWithCost_comparisons_le_work r.hits
    have order := (Chapter02.mergeSortWithCost_work_eq_length r.hits).trans_le
      (report_work_le r.hits.length)
    have build : (SuffixIndex.build t).buildComparisons ≤ t.length * (Nat.log 2 t.length + 1) :=
      suffixArrayFast_work_le t
    have query : r.trace.length + SuffixIndex.comparisons r.trace ≤
        2 * (p.length + 1) * (Nat.log 2 t.length + 2) :=
      (SuffixIndex.query_spec t p).2.1.trans (suffixArrayQueryWork_le t p)
    rw [(Chapter02.mergeSortWithCost_perm r.hits).length_eq]
    dsimp only
    unfold r at *
    omega

/-- A state at a text boundary, with the work of reading the following
symbol. For an empty pattern the unit charge records the boundary itself. -/
structure Boundary where
  consumed : Nat
  state : Nat
  charge : Nat
  deriving Repr, DecidableEq, Lean.ToJson

def observe (p π : List Nat) (inv : ∀ i, π.getD i 0 < i + 1) :
    Nat → Nat → List Nat → Recorded (List Nat × Nat) Boundary
  | n, q, [] => ⟨(if q == p.length then [n - p.length] else [], 0), [⟨n,q,0⟩]⟩
  | n, q, a :: as =>
      let step := kmpStepWithCost p π q a inv
      let tail := observe p π inv (n+1) step.1 as
      ⟨(if q == p.length then (n - p.length) :: tail.result.1 else tail.result.1,
        step.2 + tail.result.2), ⟨n,q,step.2⟩ :: tail.events⟩

theorem observe_spec (p π : List Nat) (inv : ∀ i, π.getD i 0 < i + 1)
    (n q : Nat) (t : List Nat) :
    let r := observe p π inv n q t
    r.result = KMPExecution.scan p π p.length inv n q t ∧
    (r.events.map Boundary.charge).sum = r.result.2 := by
  induction t generalizing n q with
  | nil => simp [observe, KMPExecution.scan]
  | cons a as ih =>
    obtain ⟨erase, count⟩ := ih (n+1) (kmpStepWithCost p π q a inv).1
    simp only [observe, KMPExecution.scan, List.map_cons, List.sum_cons, count, erase,
      and_self]

/-- Every observed state is the state of the Chapter 32 automaton after the
corresponding prefix, including states reached by following failure links. -/
theorem observe_state (p π : List Nat) (inv : ∀ i, π.getD i 0 < i + 1)
    (hp : 0 < p.length) (table : π = computePrefixFunction p)
    (n q : Nat) (hq : q ≤ p.length) (t : List Nat)
    (e : Boundary) (h : e ∈ (observe p π inv n q t).events) :
    ∃ xs ys, t = xs ++ ys ∧ e.consumed = n + xs.length ∧ e.state = deltaStar p q xs := by
  induction t generalizing n q with
  | nil =>
    simp only [observe, List.mem_singleton] at h
    subst e
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons a as ih =>
    simp only [observe, List.mem_cons] at h
    rcases h with h | h
    · subst e
      exact ⟨[], a :: as, rfl, rfl, rfl⟩
    · have step : (kmpStepWithCost p π q a inv).1 = delta p q a := by
        rw [kmpStepWithCost_result]
        exact kmpStep_eq_delta _ _ _ _ hp inv (by rw [table]; exact computePrefixFunction_correct p) hq
      rw [step] at h
      obtain ⟨xs,ys,ht,hn,hs⟩ := ih (n+1) (delta p q a) (suffixLen_le _ _) h
      refine ⟨a::xs, ys, by rw [ht]; rfl, ?_, hs⟩
      rw [List.length_cons]
      omega

structure KmpRun where
  table : List Nat
  output : KMPExecution.Result
  boundaries : List Boundary

/-- Use the same failure table for the charged scan and the state history. -/
def kmp (t p : List Nat) : KmpRun :=
  let table := computePrefixFunctionWithCost p
  if p.length = 0 then
    let boundaries := List.range (t.length + 1)
    ⟨table.1, ⟨boundaries, table.2, t.length + 1⟩, boundaries.map (⟨·,0,1⟩)⟩
  else
    have inv : ∀ i, table.1.getD i 0 < i + 1 := by
      rw [show table.1 = _ from computePrefixFunctionWithCost_result p]
      exact computePrefixFunction_inv p
    let r := observe p table.1 inv 0 0 t
    ⟨table.1, ⟨r.result.1, table.2, r.result.2⟩, r.events⟩

theorem kmp_erase (t p : List Nat) : (kmp t p).output = KMPExecution.execute p t := by
  dsimp only [kmp, KMPExecution.execute]
  split
  · rfl
  · rw [(observe_spec _ _ _ _ _ _).1]

theorem kmp_correct (t p : List Nat) :
    (kmp t p).output.positions = naiveMatcher t p ∧
    ∀ i, i ∈ (kmp t p).output.positions ↔ Occurs t p i := by
  rw [kmp_erase, (KMPExecution.execute_correct p t).1]
  exact ⟨rfl, mem_iff t p⟩

theorem kmp_work (t p : List Nat) :
    let r := kmp t p
    r.output.preparation ≤ 2 * p.length ∧ r.output.matching ≤ 2 * t.length + 1 ∧
    r.output.preparation + r.output.matching ≤ 2 * p.length + 2 * t.length + 1 := by
  dsimp only
  rw [kmp_erase]
  obtain ⟨scanEq, prepEq⟩ := KMPExecution.execute_refines p t
  refine ⟨prepEq.trans_le (computePrefixFunctionWithCost_cost_le p),
    (congrArg Prod.snd scanEq).trans_le (kmpMatcherWithCost_cost_le p t),
    (KMPExecution.execute_correct p t).2⟩

theorem kmp_charges (t p : List Nat) :
    ((kmp t p).boundaries.map Boundary.charge).sum = (kmp t p).output.matching := by
  dsimp only [kmp]
  split
  · simp [Function.comp_def]
  · exact (observe_spec _ _ _ _ _ _).2

theorem kmp_state (t p : List Nat) (e : Boundary) (h : e ∈ (kmp t p).boundaries) :
    e.consumed ≤ t.length ∧ e.state = suffixLen p (t.take e.consumed) := by
  dsimp only [kmp] at h
  split at h
  · rename_i h0
    obtain rfl : p = [] := List.length_eq_zero_iff.mp h0
    simp only [List.mem_map, List.mem_range] at h
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨Nat.le_of_lt_succ hi, (Nat.eq_zero_of_le_zero (suffixLen_le [] _)).symm⟩
  · rename_i hn
    obtain ⟨xs,ys,rfl,he,hq⟩ := observe_state p _ _ (Nat.pos_of_ne_zero hn)
      (computePrefixFunctionWithCost_result p) 0 0 (Nat.zero_le _) t e h
    rw [hq, deltaStar_eq_suffixLen _ _ _ (Nat.zero_le _), he]
    simp

/-- All five implementations return the same ordered answers.
The modulus may cause arbitrary collisions, including modulus one. -/
theorem agree (t p : List Nat) (base modulus : Nat) (pos : 0 < modulus) :
    let answer := (naive t p).1
    (rabinKarp t p base modulus).positions = answer ∧
    (dfa t p).positions = answer ∧
    (kmp t p).output.positions = answer ∧
    (suffixSearch t p).positions = answer ∧
    answer.Pairwise (· < ·) ∧
    ∀ i, i ∈ answer ↔ Occurs t p i := by
  dsimp only
  rw [naive_correct, rabinKarp_correct _ _ _ _ pos, dfa_correct, (kmp_correct _ _).1,
    suffixSearch_correct]
  exact ⟨rfl, rfl, rfl, rfl, increasing t p, mem_iff t p⟩

end CLRS.Experiments.Strings

namespace CLRS.Experiments.Replay

open Strings

/-- Each frame uses a proved prefix state. Text formatting is outside the model. -/
def kmpSample (name : String) (t p : List Nat) : Sample :=
  let r := kmp t p
  let steps := r.boundaries.map fun e =>
    let found := if e.state = p.length then s!"Match at {e.consumed - p.length}. " else ""
    let work := if p.isEmpty then "Report this boundary."
      else if e.consumed = t.length then "End of text."
      else s!"Read {t.getD e.consumed 0} next in {e.charge} control steps."
    Frame.mk s!"After {e.consumed} symbols" [s!"Matched {e.state} of {p.length}"] (found ++ work)
  let table := Frame.mk "Build the failure table" (nums r.table)
    s!"Preprocessing takes {r.output.preparation} control steps. The scan takes {r.output.matching}."
  ⟨name, s!"Text {values t} · pattern {values p}", s!"Positions {values r.output.positions}",
    table :: steps, upper (r.output.preparation + r.output.matching)
      (2*p.length + 2*t.length + 1) "control steps" "2m + 2n + 1"
      (kmp_work t p).2.2⟩

def stringLabs : List Lab := [
  ⟨"kmp", "How does a match leave enough information to find an overlapping occurrence?",
   "At each text boundary, the matched length is the longest prefix of the pattern that ends here. A complete match is reported without skipping the next possible start.",
   [kmpSample "Overlapping matches" [1,2,1,2,1] [1,2,1],
    kmpSample "Repeated symbols" [7,7,7,7] [7,7],
    kmpSample "Following failure links" [1,1,1,2,1,1,1,3] [1,1,1,3],
    kmpSample "Empty pattern" [3,2] [],
    kmpSample "Pattern longer than text" [2] [2,3],
    kmpSample "Both inputs empty" [] []]⟩]

end CLRS.Experiments.Replay
