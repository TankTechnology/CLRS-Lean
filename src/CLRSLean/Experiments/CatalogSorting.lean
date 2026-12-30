import CLRSLean.FourthEdition.Chapter_02
import CLRSLean.FourthEdition.Chapter_08

/-!
# Sorting guarantees for the measured entry points

In Chapter 2 the comparison counter comes from the right-to-left scan of the
sorted prefix. In Chapter 8 the output and the counter share one execution,
so the permutation and order guarantees apply to the measured output.
-/

namespace CLRS.Chapter02.InsertionTrace

private theorem scan_comparisons_le (x : Nat) (ys : List Nat) :
    (scan x ys).2.comparisons ≤ ys.length := by
  induction ys with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [scan]
    split <;> simp only [Event.shift, List.length_cons] <;> omega

private theorem loop_comparisons_le (acc xs : List Nat) :
    2 * ((loop acc xs).trace.map Event.comparisons).sum + xs.length ≤
      xs.length * (2 * acc.length + xs.length) := by
  induction xs generalizing acc with
  | nil => simp [loop]
  | cons x xs ih =>
    have tail := ih (scan x acc).1
    rw [(scan_perm x acc).length_eq, List.length_cons] at tail
    simp only [loop, List.map_cons, List.sum_cons, List.length_cons]
    nlinarith [scan_comparisons_le x acc]

/-- At most one key comparison for each earlier position in the prefix. -/
theorem run_comparisons_le (xs : List Nat) :
    2 * ((run xs).trace.map Event.comparisons).sum + xs.length ≤ xs.length * xs.length := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs =>
    have h := loop_comparisons_le [x] xs
    simp only [run, List.length_cons, List.length_nil] at *
    nlinarith

end CLRS.Chapter02.InsertionTrace

namespace CLRS.Chapter08

variable {α : Type} [DecidableEq α]

/-- Stability, order and permutation for the counted array controller. -/
theorem CountingExecution.execute_correct (maxKey : Nat) (key : α → Nat) (xs : List α)
    (hk : AllKeysLe key xs maxKey) :
    let ys := (CountingExecution.execute maxKey key xs).output.toList
    OrderedBy key ys ∧ (∀ k, bucket key ys k = bucket key xs k) ∧ ys.Perm xs := by
  dsimp only
  rw [CountingExecution.execute_result]
  obtain ⟨ho, hs, _, hp⟩ := countingSortBy_correct maxKey key xs hk
  exact ⟨ho, hs, hp⟩

/-- The concrete low-digit passes cover every key in the input domain. -/
theorem radixSortByWithIndexedWork_correct (base passes : Nat) (key : α → Nat) (xs : List α)
    (hb : 0 < base) (hk : ∀ x ∈ xs, key x < base ^ passes) :
    let ys := (radixSortByWithIndexedWork (base - 1) (baseDigitsLow base passes key) xs).1
    OrderedBy key ys ∧ ys.Perm xs := by
  dsimp only
  rw [radixSortByWithIndexedWork_result]
  obtain ⟨ho, _, _, hp⟩ := radixSortNatBy_correct_keyOrdered_of_bounded base passes key xs hb hk
  exact ⟨ho, hp⟩

/-- The bucket order must be compatible with the requested ranking. -/
theorem bucketSortByRankWithCost_correct (n : Nat) (bucketOf rank : α → Nat) (xs : List α)
    (hk : AllKeysLt bucketOf xs n)
    (hc : ∀ {x y : α}, bucketOf x < bucketOf y → rank x ≤ rank y) :
    let ys := (bucketSortByRankWithCost n bucketOf rank xs).1
    OrderedBy rank ys ∧ ys.Perm xs := by
  dsimp only
  rw [bucketSortByRankWithCost_result]
  obtain ⟨ho, _, hp⟩ := bucketSortByRank_correct n bucketOf rank xs hk hc
  exact ⟨ho, hp⟩

end CLRS.Chapter08
