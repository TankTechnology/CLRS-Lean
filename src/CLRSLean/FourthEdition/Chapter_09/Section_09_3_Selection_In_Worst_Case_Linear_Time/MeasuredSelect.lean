import CLRSLean.FourthEdition.Chapter_02.Section_02_2_Analyzing_Algorithms
import CLRSLean.FourthEdition.Chapter_09.Section_09_2_Selection_In_Expected_Linear_Time.PositionSelect
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time

/-!
# Measuring deterministic SELECT

This refinement computes the returned key and binary key comparisons together.
It uses counted insertion sort on each complete group and on the small-input
fallback. It runs SELECT recursively on the group medians, then partitions the
original list with the single-pass partitioner of Section 9.2.

The partition tests at most two strict inequalities per visited key. A
direct induction on the input length bounds the whole run by 60 comparisons
per key. Below 50 keys the pivot sorts the input and halves the strict
branches. From 50 keys onward the two recursive calls together shrink enough
to pay for group sorting and partitioning. A separate comparison converts
the textbook scan budget to binary tests. List operations, rank tests,
group formation and allocation are outside the comparison count.
-/

namespace CLRS.Chapter09.MeasuredSelect

open CLRS.Chapter02

/-- A single execution and the binary key tests made along its path. -/
structure Run (α : Type) where
  value : α
  comparisons : Nat
  deriving Repr, DecidableEq

/-- Prepend the comparisons already incurred by the caller. -/
def Run.after {α : Type} (r : Run α) (spent : Nat) : Run α :=
  ⟨r.value, spent + r.comparisons⟩

/-- Compare until the insertion point is reached. -/
def insert (x : Nat) : List Nat → Run (List Nat)
  | [] => ⟨[x], 0⟩
  | y :: ys =>
    if x ≤ y then ⟨x :: y :: ys, 1⟩
    else
      let r := insert x ys
      ⟨y :: r.value, 1 + r.comparisons⟩

private theorem insert_spec (x : Nat) (xs : List Nat) :
    (insert x xs).value = insertSorted x xs ∧
    (insert x xs).comparisons = insertSortedComparisons x xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons y ys ih =>
    by_cases h : x ≤ y <;> simp [insert, insertSorted, insertSortedComparisons, h, ih.1, ih.2]

/-- A small sorter that returns its comparison count in the same recursion. -/
def smallSort : List Nat → Run (List Nat)
  | [] => ⟨[], 0⟩
  | x :: xs =>
    let r := smallSort xs
    (insert x r.value).after r.comparisons

private theorem sort_spec (xs : List Nat) :
    (smallSort xs).value = insertionSort xs ∧
    (smallSort xs).comparisons = insertionSortComparisons xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [smallSort, Run.after, ih.1, ih.2, insertionSort, insertionSortComparisons]
    exact ⟨(insert_spec _ _).1, by rw [(insert_spec _ _).2, Nat.add_comm]⟩

private theorem pairwise_of_ordered {xs : List Nat} (h : Ordered xs) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (ordered_allLe_tail h) (ih (ordered_tail h))

/-- Rank lookup in a small sorted block, including the empty block. -/
def small (k : Nat) (xs : List Nat) : Run (Option Nat) :=
  let r := smallSort xs
  ⟨r.value[k]?, r.comparisons⟩

private theorem small_value (k : Nat) (xs : List Nat) :
    (small k xs).value = selectByRank? k xs := by
  have h : insertionSort xs = sortedCopy xs :=
    List.Perm.eq_of_pairwise' (pairwise_of_ordered (insertionSort_sorted xs))
      (sortedCopy_pairwise xs) ((insertionSort_perm xs).trans (sortedCopy_perm xs).symm)
  simp only [small, (sort_spec xs).1, h, selectByRank?]

private theorem small_le (k : Nat) (xs : List Nat) :
    (small k xs).comparisons ≤ insertionSortWorstComparisons xs.length := by
  simp only [small, (sort_spec xs).2]
  exact insertionSortComparisons_le_worst xs

/-- First find every group median, retaining the comparisons used by all groups. -/
def groupMedians : List (List Nat) → Run (Option (List Nat))
  | [] => ⟨some [], 0⟩
  | g :: gs =>
    let m := small 2 g
    let ms := groupMedians gs
    ⟨match m.value, ms.value with
     | some x, some xs => some (x :: xs)
     | _, _ => none, m.comparisons + ms.comparisons⟩

private theorem group_value (gs : List (List Nat)) :
    (groupMedians gs).value = medianOfFiveGroups? gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [groupMedians, small_value, ih, medianOfFiveGroups?, medianOfFive?]
    cases selectByRank? 2 g <;> cases medianOfFiveGroups? gs <;> rfl

private theorem group_le (gs : List (List Nat)) (hl : ∀ g ∈ gs, g.length = 5) :
    (groupMedians gs).comparisons ≤ 10 * gs.length := by
  induction gs with
  | nil => simp [groupMedians]
  | cons g gs ih =>
    have hg := small_le 2 g
    rw [hl g (by simp)] at hg
    change (small 2 g).comparisons ≤ 10 at hg
    have ht := ih fun y hy => hl y (by simp [hy])
    simp only [groupMedians, List.length_cons]
    omega

abbrev Pivot := List Nat → Run (Option Nat)

/-- Run only the selected strict branch and include both pivot and partition costs. -/
def loop (pick : Pivot) : Nat → Nat → List Nat → Run (Option Nat)
  | 0, _, _ => ⟨none, 0⟩
  | fuel + 1, k, xs =>
    let m := pick xs
    match m.value with
    | none => m
    | some p =>
      let b := PositionSelect.partition p xs
      let r :=
        if k < b.low.length then loop pick fuel k b.low
        else if k < b.low.length + b.equal then ⟨some p, 0⟩
        else loop pick fuel (k - (b.low.length + b.equal)) b.high
      r.after (m.comparisons + b.comparisons)

private structure PivotSpec (pick : Pivot) (ref : List Nat → Option Nat)
    (budget : List Nat → Nat) : Prop where
  value : ∀ xs, (pick xs).value = ref xs
  cost : ∀ xs, (pick xs).comparisons ≤ 2 * budget xs
  miss : ∀ xs, ref xs = none → (pick xs).comparisons = 0

private theorem loop_spec {pick : Pivot} {ref : List Nat → Option Nat}
    {budget : List Nat → Nat} (hp : PivotSpec pick ref budget) (fuel k : Nat) (xs : List Nat) :
    (loop pick fuel k xs).value = selectWithPivotFuel? ref fuel k xs ∧
    (loop pick fuel k xs).comparisons ≤
      2 * selectCostFuel ref (fun ys => ys.length + budget ys) fuel k xs := by
  induction fuel generalizing k xs with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ fuel ih =>
    cases h : ref xs with
    | none =>
      have he := (hp.value xs).trans h
      simp [loop, he, selectWithPivotFuel?, h, selectCostFuel, hp.miss xs h]
    | some p =>
      have he := (hp.value xs).trans h
      have hpart := PositionSelect.partition_correct p xs
      have hc := hpart.comparisons
      rw [hpart.scanned] at hc
      have hm := hp.cost xs
      simp only [loop, he, hpart.threshold]
      simp only [hpart.low, hpart.high,
        selectWithPivotFuel?, selectCostFuel, h, ltCount]
      split
      · have hrec := ih k (xs.filter fun y => decide (y < p))
        simp only [Run.after]
        exact ⟨hrec.1, by omega⟩
      · split
        · simp only [Run.after]
          exact ⟨trivial, by omega⟩
        · have hrec := ih (k - leCount p xs) (xs.filter fun y => decide (p < y))
          simp only [Run.after]
          exact ⟨hrec.1, by omega⟩

private def fallback (xs : List Nat) : Run (Option Nat) := small (xs.length / 2) xs

private theorem fallback_spec (xs : List Nat) :
    (fallback xs).value = deterministicPivot? xs ∧
    (fallback xs).comparisons ≤ 2 * (xs.length * xs.length) := by
  refine ⟨small_value _ _, (small_le _ _).trans ?_⟩
  unfold insertionSortWorstComparisons
  have h := triangular_le_square (xs.length - 1)
  have hm : (xs.length - 1) * (xs.length - 1) ≤ xs.length * xs.length :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Build a pivot using complete groups of five and select recursively on the
medians. Small inputs follow the exact-median branch of the reference rule. -/
def pivot : Nat → Pivot
  | 0 => fallback
  | depth + 1 => fun xs =>
    if xs.length < 50 then fallback xs
    else
      let m := groupMedians (fullGroupsOfFive xs)
      match m.value with
      | some (y :: ys) =>
        (loop (pivot depth) (y :: ys).length ((y :: ys).length / 2) (y :: ys)).after
          m.comparisons
      | _ => (fallback xs).after m.comparisons

private theorem pivot_spec (depth : Nat) :
    PivotSpec (pivot depth) (recursiveMedianOfMediansPivotFuel? depth)
      (recursiveMedianOfMediansPivotComparisonCostFuel depth) := by
  induction depth with
  | zero =>
    constructor
    · intro xs
      simpa only [pivot, recursiveMedianOfMediansPivotFuel?] using (fallback_spec xs).1
    · intro xs
      simpa only [pivot, recursiveMedianOfMediansPivotComparisonCostFuel] using
        (fallback_spec xs).2
    · intro xs h
      by_cases he : xs = []
      · subst xs; rfl
      obtain ⟨p,hp⟩ := recursiveMedianOfMediansPivotFuel?_isSome_of_ne_nil 0 he
      simp [h] at hp
  | succ d ih =>
    have both (xs : List Nat) :
        (pivot (d+1) xs).value = recursiveMedianOfMediansPivotFuel? (d+1) xs ∧
        (pivot (d+1) xs).comparisons ≤ 2 * recursiveMedianOfMediansPivotComparisonCostFuel
          (d+1) xs := by
      by_cases hs : xs.length < 50
      · simpa only [pivot, recursiveMedianOfMediansPivotFuel?,
          recursiveMedianOfMediansPivotComparisonCostFuel, hs, if_true] using fallback_spec xs
      obtain ⟨ms, hm⟩ := fullGroupsOfFive_medianOfFiveGroups?_isSome xs
      have hlen := (fullGroupsOfFive_medianGroupCertificates hm).1
      cases ms with
      | nil =>
        have hnear := fullGroupsOfFive_length_near xs
        rw [hlen] at hnear
        simp only [List.length_nil] at hnear
        omega
      | cons y ys =>
        have hgroup := group_le (fullGroupsOfFive xs) (fun _ hmem => fullGroupsOfFive_lengths hmem)
        have hsize := fullGroupsOfFive_length_mul_five_le xs
        have hrec := loop_spec ih (y :: ys).length ((y :: ys).length / 2) (y :: ys)
        simp only [pivot, recursiveMedianOfMediansPivotFuel?,
          recursiveMedianOfMediansPivotComparisonCostFuel, hs, if_false, group_value, hm,
          Run.after, selectCost, selectWithPivot?]
        exact ⟨hrec.1, by omega⟩
    refine ⟨fun xs => (both xs).1, fun xs => (both xs).2, ?_⟩
    intro xs h
    by_cases he : xs = []
    · subst xs
      simp [pivot, fallback, small, smallSort]
    obtain ⟨p,hp⟩ := recursiveMedianOfMediansPivotFuel?_isSome_of_ne_nil (d+1) he
    simp [h] at hp

/-- Deterministic selection with a fresh pivot budget at each top-level split. -/
def select (k : Nat) (xs : List Nat) : Run (Option Nat) :=
  loop (fun ys => pivot ys.length ys) xs.length k xs

private theorem top_spec :
    PivotSpec (fun xs => pivot xs.length xs) recursiveMedianOfMediansPivot?
      recursiveMedianOfMediansPivotComparisonCost :=
  ⟨fun xs => (pivot_spec xs.length).value xs, fun xs => (pivot_spec xs.length).cost xs,
    fun xs => (pivot_spec xs.length).miss xs⟩

/-- Erasure holds for arbitrary ranks, including failures. -/
theorem select_erase (k : Nat) (xs : List Nat) :
    (select k xs).value = recursiveMedianOfMediansSelect? k xs :=
  (loop_spec top_spec xs.length k xs).1

/-- Binary comparisons are at most twice the budget that charges one scan per key. -/
theorem select_comparisons_budget (k : Nat) (xs : List Nat) :
    (select k xs).comparisons ≤ 2 * recursiveMedianOfMediansComparisonCost k xs :=
  (loop_spec top_spec xs.length k xs).2

/-- Small inputs use at most 24 comparisons per key since n - 1 ≤ 48. -/
private theorem small_pivot_le {xs : List Nat} (h : xs.length < 50) :
    (fallback xs).comparisons ≤ 24 * xs.length := by
  have ht := triangular_eq_mul_two (xs.length - 1)
  have hb := small_le (xs.length / 2) xs
  unfold insertionSortWorstComparisons at hb
  unfold fallback
  cases hn : xs.length with
  | zero => simpa [hn, triangular] using hb
  | succ n =>
    rw [hn] at ht hb
    simp only [Nat.add_sub_cancel] at ht hb
    have := Nat.mul_le_mul_right (n + 1) (show n ≤ 48 by omega)
    omega

/-- The outer loop refreshes pivot depth. Nested loops keep a fixed depth
large enough for the entire remaining subproblem. -/
private def Enough (pick : Pivot) (n : Nat) : Prop :=
  ∀ ys : List Nat, ys.length ≤ n → ∃ d, ys.length ≤ d ∧ pick ys = pivot d ys

private theorem Enough.mono {pick : Pivot} {n m : Nat} (h : Enough pick n)
    (hm : m ≤ n) : Enough pick m := fun ys hy => h ys (hy.trans hm)

/-- Prove the recurrence on measured runs. Small pivots halve both strict
branches. Otherwise the medians occupy at most n / 5 positions and the
remaining branch has size at most (7n + 12) / 10. -/
private theorem loop_linear (xs : List Nat) (pick : Pivot) (fuel k : Nat)
    (ready : Enough pick xs.length) :
    (loop pick fuel k xs).comparisons ≤ 60 * xs.length := by
  induction xs using (measure List.length).wf.induction generalizing pick fuel k with
  | h xs ih =>
    cases fuel with
    | zero => simp [loop]
    | succ fuel =>
      obtain ⟨d, hd, hp⟩ := ready xs le_rfl
      cases hv : recursiveMedianOfMediansPivotFuel? d xs with
      | none =>
        simp [loop, hp, (pivot_spec d).value xs, hv, (pivot_spec d).miss xs hv]
      | some p =>
        have hmem := recursiveMedianOfMediansPivotFuel?_mem d hv
        have hn : 0 < xs.length := List.length_pos_iff_ne_nil.mpr (by
          intro h; simp [h] at hmem)
        have part := PositionSelect.partition_correct p xs
        have scan := part.comparisons
        rw [part.scanned] at scan
        have room (b : Nat) (hb : b = ltCount p xs ∨ b = gtCount p xs) :
            b < xs.length ∧
              60 * b + (pivot d xs).comparisons + 2 * xs.length ≤ 60 * xs.length := by
          cases d with
          | zero => omega
          | succ d =>
            by_cases hs : xs.length < 50
            · have hdet : deterministicPivot? xs = some p := by
                simpa [recursiveMedianOfMediansPivotFuel?, hs] using hv
              have hh := deterministicPivot?_half_partition_size_bound hdet
              have hc := small_pivot_le hs
              simp only [pivot, if_pos hs]
              omega
            · obtain ⟨ms, hm⟩ := fullGroupsOfFive_medianOfFiveGroups?_isSome xs
              have hlen := (fullGroupsOfFive_medianGroupCertificates hm).1
              have hsize := fullGroupsOfFive_length_mul_five_le xs
              have hg := group_le (fullGroupsOfFive xs) (fun _ h => fullGroupsOfFive_lengths h)
              have hbnd := recursiveMedianOfMediansPivotFuel?_partition_size_bound (d+1) hv
              cases ms with
              | nil =>
                have hnear := fullGroupsOfFive_length_near xs
                rw [List.length_nil] at hlen
                omega
              | cons y ys =>
                have hr := ih (y :: ys) (show (y :: ys).length < xs.length by omega)
                  (pivot d) (y :: ys).length ((y :: ys).length / 2)
                  (fun zs hz => ⟨d, by omega, rfl⟩)
                simp only [pivot, if_neg hs, group_value, hm, Run.after]
                omega
        have lo := room _ (.inl (show _ = ltCount p xs from congrArg List.length part.low))
        have hi := room _ (.inr (show _ = gtCount p xs from congrArg List.length part.high))
        simp only [loop, hp, (pivot_spec d).value xs, hv, Run.after]
        split
        · have hr := ih _ lo.1 pick fuel k (ready.mono lo.1.le)
          omega
        · split
          · simp only
            omega
          · have hr := ih _ hi.1 pick fuel (k - ((PositionSelect.partition p xs).low.length +
                (PositionSelect.partition p xs).equal)) (ready.mono hi.1.le)
            omega

/-- The comparison count is linear even when the requested rank is invalid. -/
theorem select_comparisons_le (k : Nat) (xs : List Nat) :
    (select k xs).comparisons ≤ 60 * xs.length :=
  loop_linear xs _ _ _ (fun ys _ => ⟨ys.length, le_rfl, rfl⟩)

/-- A single run supplies the answer, a rank certificate and a worst-case bound. -/
theorem select_correct {k : Nat} {xs : List Nat} (hk : k < xs.length) :
    ∃ x, (select k xs).value = some x ∧ RankCertificate xs k x ∧
      (select k xs).comparisons ≤ 60 * xs.length := by
  obtain ⟨x,h⟩ := recursiveMedianOfMediansSelect?_isSome_of_lt hk
  exact ⟨x, (select_erase k xs).trans h, recursiveMedianOfMediansSelect?_correct h,
    select_comparisons_le _ _⟩

end CLRS.Chapter09.MeasuredSelect
