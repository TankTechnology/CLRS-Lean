import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.IndexedQuicksort
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time.Randomized_Select

/-!
# RANDOMIZED-SELECT by input position

At each recursive call, sample a position of the current unsorted list.
One traversal partitions the list into lower, equal and higher keys. Only
the selected strict side is visited next, even when the pivot has duplicates.
The code records both the number of keys inspected and the number of binary
key comparisons. The proof uses the finite choice trees from Chapter 7.
-/

namespace CLRS.Chapter09.PositionSelect

open Chapter07.Indexed

/-- Only the multiplicity of the pivot is needed from the middle block. -/
structure Partition where
  low : List Nat
  equal : Nat
  high : List Nat
  scanned : Nat
  comparisons : Nat
  deriving Repr, DecidableEq

/-- Test {lit}`x < pivot` first. Only the other branch tests {lit}`pivot < x`. -/
def partition (pivot : Nat) : List Nat → Partition
  | [] => ⟨[], 0, [], 0, 0⟩
  | x :: xs =>
    let b := partition pivot xs
    if x < pivot then
      ⟨x :: b.low, b.equal, b.high, b.scanned + 1, b.comparisons + 1⟩
    else if pivot < x then
      ⟨b.low, b.equal, x :: b.high, b.scanned + 1, b.comparisons + 2⟩
    else
      ⟨b.low, b.equal + 1, b.high, b.scanned + 1, b.comparisons + 2⟩

structure PartitionSpec (pivot : Nat) (xs : List Nat) (b : Partition) : Prop where
  low : b.low = xs.filter (fun y => decide (y < pivot))
  high : b.high = xs.filter (fun y => decide (pivot < y))
  threshold : b.low.length + b.equal = leCount pivot xs
  scanned : b.scanned = xs.length
  comparisons : b.comparisons + b.low.length = 2 * b.scanned

theorem partition_correct (p : Nat) (xs : List Nat) : PartitionSpec p xs (partition p xs) := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨hl, hh, ht, hs, hc⟩
    rcases lt_trichotomy x p with h | rfl | h
    · rw [partition, if_pos h]
      constructor <;> simp [h, h.not_gt, h.le, hl, hh, hs, leCount] at * <;> omega
    · rw [partition, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
      constructor <;> simp [hl, hh, hs, leCount] at * <;> omega
    · rw [partition, if_neg h.not_gt, if_pos h]
      constructor <;> simp [h, h.not_gt, h.not_ge, hl, hh, hs, leCount] at * <;> omega

structure Result where
  value : Option Nat
  scanned : Nat
  comparisons : Nat
  deriving Repr, DecidableEq

def charge (b : Partition) (r : Result) : Result :=
  ⟨r.value, b.scanned + r.scanned, b.comparisons + r.comparisons⟩

/-- Select at most one continuation and charge the actual partition counters. -/
def branch (recur : Nat → List Nat → Choices Result) (k : Nat) (xs : List Nat)
    (pivot : Nat) : Choices Result :=
  let b := partition pivot xs
  let next := if k < b.low.length then recur k b.low
    else if k < b.low.length + b.equal then .done ⟨some pivot, 0, 0⟩
    else recur (k - (b.low.length + b.equal)) b.high
  next.bind fun r => .done (charge b r)

/-- Fuel bounded by input length suffices, because each strict side excludes
at least the sampled occurrence. There is no sorting in the pivot choice. -/
def program : Nat → Nat → List Nat → Choices Result
  | 0, _, _ => .done ⟨none, 0, 0⟩
  | _ + 1, _, [] => .done ⟨none, 0, 0⟩
  | fuel + 1, k, x :: xs =>
    .pick (x :: xs).length (by simp) fun i => branch (program fuel) k (x :: xs) ((x :: xs).get i)

/-- Fix all draws in execution order. An invalid rank yields {lit}`none`. -/
def select (s : Schedule) (k : Nat) (xs : List Nat) : Result :=
  (program xs.length k xs).run s 0

/-- Duplicate-aware rank correctness, success on valid inputs and the local
comparison bound accumulated over all visited subproblems. -/
structure Spec (xs : List Nat) (k : Nat) (o : Result) : Prop where
  rank : ∀ x, o.value = some x → RankCertificate xs k x
  success : k < xs.length → ∃ x, o.value = some x
  comparisons : o.comparisons ≤ 2 * o.scanned

private theorem branch_correct {k fuel p : Nat} {xs : List Nat} (hp : p ∈ xs)
    (hf : xs.length ≤ fuel + 1)
    (ih : ∀ {j : Nat} {ys : List Nat}, ys.length ≤ fuel →
       (program fuel j ys).All (Spec ys j)) :
    (branch (program fuel) k xs p).All (Spec xs k) := by
  have h := partition_correct p xs
  have hc := h.comparisons
  unfold branch
  dsimp only
  rw [h.threshold, h.low, h.high]
  split
  · rename_i hk
    have hs := filter_length_lt_of_mem_false (fun y => decide (y < p)) hp (by simp)
    apply (ih (j := k) (ys := xs.filter fun y => decide (y < p)) (by omega)).bind
    intro r hr
    refine ⟨fun x hx => rankCertificate_low_lift (hr.rank x hx), fun _ => hr.success hk, ?_⟩
    have := hr.comparisons
    simp only [charge]
    omega
  · rename_i hk
    split
    · rename_i hm
      rw [Choices.bind, Choices.All]
      refine ⟨?_, fun _ => ⟨p, rfl⟩, ?_⟩
      · intro x hx
        have : p = x := Option.some.inj hx
        subst x
        exact rankCertificate_pivot hp hk hm
      · simp only [charge]
        omega
    · rename_i hm
      have hs := filter_length_lt_of_mem_false (fun y => decide (p < y)) hp (by simp)
      apply (ih (j := k - leCount p xs) (ys := xs.filter fun y => decide (p < y))
        (by omega)).bind
      intro r hr
      refine ⟨fun x hx => rankCertificate_high_lift (le_of_not_gt hm) (hr.rank x hx), ?_, ?_⟩
      · intro hvalid
        apply hr.success
        change k - leCount p xs < gtCount p xs
        rw [gtCount_eq_length_sub_leCount]
        omega
      · have := hr.comparisons
        simp only [charge]
        omega

theorem program_correct {fuel k : Nat} {xs : List Nat} (hf : xs.length ≤ fuel) :
    (program fuel k xs).All (Spec xs k) := by
  induction fuel generalizing xs k with
  | zero =>
    exact ⟨fun _ h => by contradiction, fun h => by omega, le_rfl⟩
  | succ fuel ih =>
    cases xs with
    | nil => exact ⟨fun _ h => by contradiction, fun h => by simp at h, le_rfl⟩
    | cons x xs =>
      rw [program, Choices.All]
      intro i
      exact branch_correct (List.get_mem _ _) hf ih

theorem select_correct (s : Schedule) (k : Nat) (xs : List Nat) :
    Spec xs k (select s k xs) :=
  (program_correct le_rfl).run s 0

/-- Every valid rank returns an input element with its exact rank certificate. -/
theorem select_success (s : Schedule) {k : Nat} {xs : List Nat} (hk : k < xs.length) :
    ∃ x ∈ xs, (select s k xs).value = some x ∧ RankCertificate xs k x := by
  have h := select_correct s k xs
  obtain ⟨x, hx⟩ := h.success hk
  exact ⟨x, (h.rank x hx).1, hx, h.rank x hx⟩

private theorem unique_rank {xs : List Nat} {k x y : Nat}
    (hx : RankCertificate xs k x) (hy : RankCertificate xs k y) : x = y := by
  have bound (a b : Nat) (hab : a < b) : leCount a xs ≤ ltCount b xs := by
    obtain _ | b := b
    · omega
    simpa [leCount, ltCount, Nat.lt_succ_iff] using
      leCount_mono_of_le (Nat.le_of_lt_succ hab) xs
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((not_lt_of_ge hy.2.1) (lt_of_lt_of_le hx.2.2 (bound _ _ h)))
  · exact h
  · exact False.elim ((not_lt_of_ge hx.2.1) (lt_of_lt_of_le hy.2.2 (bound _ _ h)))

/-- Erasing the counters agrees with the sorting specification at every rank,
including ranks outside the list. -/
theorem select_erase (s : Schedule) (k : Nat) (xs : List Nat) :
    (select s k xs).value = selectByRank? k xs := by
  by_cases hk : k < xs.length
  · obtain ⟨x, _, hx, hr⟩ := select_success s hk
    obtain ⟨y, hy⟩ := selectByRank?_isSome_of_lt hk
    rw [hx, hy, unique_rank hr (selectByRank?_rankCorrect hy)]
  · have hn : selectByRank? k xs = none := by
      unfold selectByRank?
      rw [List.getElem?_eq_none (by rw [(sortedCopy_perm xs).length_eq]; omega)]
    rw [hn]
    cases h : (select s k xs).value with
    | none => rfl
    | some x =>
      have hl := ((select_correct s k xs).rank x h).2.2
      have hu : leCount x xs ≤ xs.length := List.length_filter_le _ _
      omega

end CLRS.Chapter09.PositionSelect
