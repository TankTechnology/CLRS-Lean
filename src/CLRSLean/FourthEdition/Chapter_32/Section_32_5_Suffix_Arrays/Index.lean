import CLRSLean.FourthEdition.Chapter_32.Section_32_5_Suffix_Arrays

/-!
# Repeated queries on a stored suffix index

The sort happens once. Each search logs its array accesses and the number of
three-way character comparisons at each probe. Reporting reads one entry per
match. Traversing the list representing the text to reach a suffix, storage
allocation and bounds checks are outside those counters.
-/

namespace CLRS.Chapter32.SuffixIndex

variable {α : Type} [LinearOrder α]

/-- A prefix match passes the lower bound and fails the strict upper bound. -/
def comparePrefix (upper : Bool) : Text α → Text α → Bool × ℕ
  | [], _ => (!upper, 0)
  | _ :: _, [] => (false, 0)
  | x :: xs, y :: ys =>
    if x = y then
      let next := comparePrefix upper xs ys
      (next.1, next.2 + 1)
    else (decide (x < y), 1)

theorem comparePrefix_spec (upper : Bool) (p s : Text α) :
    (comparePrefix upper p s).1 =
      (if upper then decide (patternGT p s) else decide (patternLE p s)) ∧
    (comparePrefix upper p s).2 ≤ p.length := by
  induction p generalizing s with
  | nil =>
    cases upper <;> simp [comparePrefix, patternGT, patternLE, CLRS.Chapter32.nil_le]
  | cons x xs ih =>
    cases s with
    | nil => cases upper <;> simp [comparePrefix, patternGT, patternLE, le_iff_lt_or_eq] <;> omega
    | cons y ys =>
      rcases ih ys with ⟨hv, hc⟩
      by_cases he : x = y
      · subst y
        constructor
        · cases upper <;> simp [comparePrefix, patternGT, patternLE, le_iff_lt_or_eq] at hv ⊢ <;> exact hv
        · simpa [comparePrefix] using hc
      · have hne : y ≠ x := Ne.symm he
        cases upper <;> simp [comparePrefix, patternGT, patternLE, List.cons_lt_cons_iff,
          le_iff_lt_or_eq, he, hne, List.length_pos_iff] <;> tauto

structure Probe where
  slot : ℕ
  comparisons : ℕ
  deriving Repr

structure Bound where
  position : ℕ
  trace : List Probe

def search (probe : ℕ → Bool × ℕ) (sa : Array ℕ) (lo hi : ℕ) : Bound :=
  if lo < hi then
    let mid := (lo + hi) / 2
    let outcome := probe (sa[mid]?.getD 0)
    let next := if outcome.1 then search probe sa lo mid else search probe sa (mid + 1) hi
    ⟨next.position, ⟨mid, outcome.2⟩ :: next.trace⟩
  else ⟨lo, []⟩
termination_by hi - lo

def comparisons (tr : List Probe) := (tr.map Probe.comparisons).sum

theorem search_spec (probe : ℕ → Bool × ℕ) (P : ℕ → Bool) (m : ℕ)
    (hp : ∀ i, (probe i).1 = P i ∧ (probe i).2 ≤ m)
    (sa : Array ℕ) (lo hi : ℕ) :
    let r := search probe sa lo hi
    (r.position, r.trace.length) = binarySearchFirstCostAux P sa.toList lo hi ∧
    comparisons r.trace ≤ r.trace.length * m ∧
    ∀ e ∈ r.trace, lo ≤ e.slot ∧ e.slot < hi := by
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h d ih =>
    dsimp only
    rw [search, binarySearchFirstCostAux]
    by_cases hlt : lo < hi
    · set mid := (lo + hi) / 2
      have hmid : lo ≤ mid ∧ mid < hi := by unfold mid; omega
      set i := sa[mid]?.getD 0
      have he : sa.toList.getD mid 0 = i := by
        simp [List.getD_eq_getElem?_getD, i]
      simp only [hlt, ↓reduceIte, he]
      rw [(hp i).1]
      have hc := (hp i).2
      by_cases hb : P i = true
      · obtain ⟨hv, ht, hr⟩ := ih (mid - lo) (by omega) lo mid rfl
        simp only [if_pos hb, List.length_cons, Nat.add_mul, one_mul]
        rw [← hv]
        refine ⟨rfl, ?_, ?_⟩
        · simp only [comparisons, List.map_cons, List.sum_cons] at *
          exact (Nat.add_le_add hc ht).trans_eq (Nat.add_comm _ _)
        · intro e hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hmid
          · exact ⟨(hr e hm).1, lt_trans (hr e hm).2 hmid.2⟩
      · obtain ⟨hv, ht, hr⟩ := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl
        simp only [if_neg hb, List.length_cons, Nat.add_mul, one_mul]
        rw [← hv]
        refine ⟨rfl, ?_, ?_⟩
        · simp only [comparisons, List.map_cons, List.sum_cons] at *
          exact (Nat.add_le_add hc ht).trans_eq (Nat.add_comm _ _)
        · intro e hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hmid
          · have := hr e hm
            omega
    · simp [hlt, comparisons]

structure Index (α : Type) where
  text : Text α
  slots : Array ℕ
  buildComparisons : ℕ

def build (t : Text α) : Index α :=
  let sorted := mergeSortWithCost t (List.range t.length)
  ⟨t, sorted.1.toArray, sorted.2⟩

structure Answer where
  hits : List ℕ
  trace : List Probe

def query (idx : Index α) (p : Text α) : Answer :=
  let bound := fun up => search (fun i => comparePrefix up p (suffixAt idx.text i))
    idx.slots 0 idx.slots.size
  let lo := bound false
  let hi := bound true
  ⟨(idx.slots.extract lo.position hi.position).toList, lo.trace ++ hi.trace⟩


private theorem bound_spec (t p : Text α) (up : Bool) :
    let probe := fun i => comparePrefix up p (suffixAt t i)
    let ref := if up then upperDecide t p else lowerDecide t p
    let sa := suffixArrayFast t
    let r := search probe sa.toArray 0 sa.length
    (r.position, r.trace.length) = binarySearchFirstCost ref sa ∧
    comparisons r.trace ≤ r.trace.length * p.length ∧
    ∀ e ∈ r.trace, e.slot < sa.length := by
  let sa := suffixArrayFast t
  let ref := if up then upperDecide t p else lowerDecide t p
  let probe := fun i => comparePrefix up p (suffixAt t i)
  have hp : ∀ i, (probe i).1 = ref i ∧ (probe i).2 ≤ p.length := by
    intro i
    cases up
    · exact comparePrefix_spec false p (suffixAt t i)
    · exact comparePrefix_spec true p (suffixAt t i)
  obtain ⟨hv, hc, he⟩ := search_spec probe ref _ hp sa.toArray 0 sa.length
  exact ⟨hv, hc, fun e h => (he e h).2⟩

/-- The actual two searches recover the reference answer. Every logged read
is in range and the sum of reads and character comparisons fits the existing
query budget. Reporting costs one additional copy per returned position. -/
theorem query_spec (t p : Text α) :
    let r := query (build t) p
    r.hits = suffixArrayRange t p ∧
    r.trace.length + comparisons r.trace ≤ suffixArrayQueryWork t p ∧
    ∀ e ∈ r.trace, e.slot < t.length := by
  obtain ⟨lo, lc, lr⟩ := bound_spec t p false
  obtain ⟨hi, hc, hr⟩ := bound_spec t p true
  have len : (suffixArrayFast t).length = t.length := by
    simpa using (suffixArrayFast_valid t).1.length_eq
  simp only [Bool.false_eq_true, ↓reduceIte, binarySearchFirstCost] at lo hi
  have hs : (build t).slots = (suffixArrayFast t).toArray := rfl
  have hx : (build t).text = t := rfl
  simp only [query, hs, hx, List.size_toArray]
  refine ⟨?_, ?_, ?_⟩
  · have l := congrArg Prod.fst lo
    have h := congrArg Prod.fst hi
    simp only [binarySearchFirstCostAux_fst] at l h
    rw [Array.toList_extract, List.toList_toArray, l, h]
    rfl
  · simp only [suffixArrayQueryWork, binarySearchFirstCost, ← lo, ← hi, comparisons,
      List.map_append, List.sum_append, List.length_append, Nat.mul_add, Nat.mul_one,
      Nat.add_mul]
    unfold comparisons at lc hc
    omega
  · intro e hm
    rw [← len]
    exact (List.mem_append.mp hm).elim (lr e) (hr e)

theorem query_mem_iff (t p : Text α) (i : ℕ) :
    i ∈ (query (build t) p).hits ↔ i < t.length ∧ isPrefix p (suffixAt t i) := by
  rw [(query_spec t p).1, suffixArrayRange_mem_iff]

/-- One trace unit for each probe, character comparison and reported match. -/
def Answer.work (r : Answer) : ℕ :=
  r.trace.length + comparisons r.trace + r.hits.length

/-- The same prepared array serves every pattern in a batch. -/
def batch (t : Text α) (ps : List (Text α)) : ℕ × List Answer :=
  let idx := build t
  (idx.buildComparisons, ps.map (query idx))

/-- Construction charges whole-suffix comparisons once. Output length is
charged separately for every pattern, including repeated queries. -/
theorem batch_work (t : Text α) (ps : List (Text α)) :
    (batch t ps).1 + ((batch t ps).2.map Answer.work).sum ≤
      t.length * (Nat.log 2 t.length + 1) +
      (ps.map fun p => 2 * (p.length + 1) * (Nat.log 2 t.length + 2) +
        (suffixArrayRange t p).length).sum := by
  refine Nat.add_le_add (suffixArrayFast_work_le t) ?_
  simp only [batch, List.map_map]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Answer.work]
    exact Nat.add_le_add (Nat.add_le_add ((query_spec t p).2.1.trans (suffixArrayQueryWork_le t p))
      (le_of_eq (congrArg List.length (query_spec t p).1))) ih

end CLRS.Chapter32.SuffixIndex
