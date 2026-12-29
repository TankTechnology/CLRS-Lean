import Mathlib.Data.Nat.Basic

/-!
# 7.1. Indexed PARTITION

The scan keeps a boundary {lit}`q` and visits indices {lit}`j` from the
left endpoint to just before the pivot. Each successful comparison swaps
the new key into position {lit}`q`. The final swap places the pivot there.

{lit}`lomutoPartition_correct` proves the postcondition on any nonempty
inclusive segment, with exact counts of key comparisons and swap calls.
The counts include self-swaps and exclude array copying, allocation and
machine-level memory costs.
-/

namespace CLRS
namespace Chapter07

/-- The array, the final pivot position and counters from one execution. -/
structure LomutoResult where
  array : Array Nat
  pivotIndex : Nat
  comparisons : Nat
  swaps : Nat
  deriving DecidableEq, Repr

/-- Scan {lit}`n` keys, carrying the first position in the greater-than region
and the next position to inspect. The endpoint {lit}`j + n` stays fixed. -/
private def lomutoScan (pivot : Nat) :
    (n : Nat) → (b : Array Nat) → (q j c s : Nat) →
      q ≤ j → j + n < b.size → LomutoResult
  | 0, b, q, j, c, s, hq, hb =>
    ⟨b.swap q j (by omega) (by omega), q, c, s + 1⟩
  | n + 1, b, q, j, c, s, hq, hb =>
    if b[j]'(by omega) ≤ pivot then
      lomutoScan pivot n (b.swap q j (by omega) (by omega)) (q + 1) (j + 1)
        (c + 1) (s + 1) (by omega) (by rw [Array.size_swap]; omega)
    else
      lomutoScan pivot n b q (j + 1) (c + 1) s (by omega) (by omega)

/-- CLRS PARTITION on the zero-based inclusive segment {lit}`[p, r]`.
Index proofs guarantee that each array read and exchange is in bounds. -/
def lomutoPartition (a : Array Nat) (p r : Nat)
    (hpr : p ≤ r := by omega) (hr : r < a.size := by get_elem_tactic) : LomutoResult :=
  lomutoScan a[r] (r - p) a p p 0 0 le_rfl (by omega)

/-- The original pivot separates the two regions. Positions outside
the segment retain their input values. The counters record the exact number
of comparisons and swaps, including the final pivot swap. -/
structure LomutoSpec (a : Array Nat) (p r : Nat) (hr : r < a.size)
    (out : LomutoResult) : Prop where
  perm : out.array.Perm a
  frame : ∀ k, k < p ∨ r < k → out.array[k]? = a[k]?
  lower : p ≤ out.pivotIndex
  upper : out.pivotIndex ≤ r
  pivot : out.array[out.pivotIndex]'(by rw [perm.size_eq]; omega) = a[r]
  left : ∀ k, p ≤ k → ∀ _ : k < out.pivotIndex,
    out.array[k]'(by rw [perm.size_eq]; omega) ≤ a[r]
  right : ∀ k, out.pivotIndex < k → ∀ _ : k ≤ r,
    a[r] < out.array[k]'(by rw [perm.size_eq]; omega)
  comparisons : out.comparisons = r - p
  swaps : out.swaps = out.pivotIndex - p + 1

/-! ## The loop invariant -/

/-- The scan has only touched {lit}`[p, j)`. Within that interval, {lit}`q`
separates the low keys from the high keys. -/
private structure ScanInvariant (a b : Array Nat) (x p q j : Nat) : Prop where
  perm : b.Perm a
  lower : p ≤ q
  frame : ∀ k, k < p ∨ j ≤ k → b[k]? = a[k]?
  low : ∀ k, p ≤ k → k < q → ∀ hk : k < b.size, b[k] ≤ x
  high : ∀ k, q ≤ k → k < j → ∀ hk : k < b.size, x < b[k]

namespace ScanInvariant

variable {a b : Array Nat} {x p q j : Nat}

private theorem swap_frame (inv : ScanInvariant a b x p q j)
    (hq : q ≤ j) (hb : j < b.size) (k : Nat) (hk : k < p ∨ j < k) :
    (b.swap q j (by omega) hb)[k]? = a[k]? := by
  have := inv.lower
  rw [Array.getElem?_swap, if_neg (by omega : j ≠ k), if_neg (by omega : q ≠ k)]
  exact inv.frame k (by omega)

/-- The old boundary key moves to {lit}`j` when the high region is nonempty. -/
private theorem swap_high (inv : ScanInvariant a b x p q j)
    (hq : q ≤ j) (hb : j < b.size) (k : Nat) (hk : q < k) (hkj : k ≤ j) :
    x < (b.swap q j (by omega) hb)[k]'(by rw [Array.size_swap]; omega) := by
  by_cases h : k = j
  · subst k
    rw [Array.getElem_swap_right]
    exact inv.high q le_rfl hk (by omega)
  · rw [Array.getElem_swap_of_ne (by omega) h]
    exact inv.high k (by omega) (by omega) (by omega)

private theorem advance_low (inv : ScanInvariant a b x p q j)
    (hq : q ≤ j) (hb : j < b.size) (hle : b[j] ≤ x) :
    ScanInvariant a (b.swap q j (by omega) hb) x p (q + 1) (j + 1) := by
  refine ⟨(Array.swap_perm _ _).trans inv.perm, Nat.le_succ_of_le inv.lower,
    fun k hk => inv.swap_frame hq hb k (by omega), ?_, ?_⟩
  · intro k hp hk hsize
    by_cases h : k = q
    · subst k
      rw [Array.getElem_swap_left]
      exact hle
    · rw [Array.getElem_swap_of_ne h (by omega)]
      exact inv.low k hp (by omega) (by omega)
  · intro k hqk hkj _
    exact inv.swap_high hq hb k (by omega) (by omega)

private theorem advance_high (inv : ScanInvariant a b x p q j)
    (hgt : ∀ hj : j < b.size, x < b[j]) :
    ScanInvariant a b x p q (j + 1) := by
  refine ⟨inv.perm, inv.lower, fun k hk => inv.frame k (by omega), inv.low, ?_⟩
  intro k hqk hkj hk
  by_cases h : k = j
  · subst k
    exact hgt hk
  · exact inv.high k hqk (by omega) hk

end ScanInvariant

private theorem lomutoScan_correct
    (a : Array Nat) (p r : Nat) (hr : r < a.size)
    (n : Nat) (b : Array Nat) (q j c s : Nat) (hq : q ≤ j) (hb : j + n < b.size)
    (hend : j + n = r) (hc : c = j - p) (hs : s = q - p)
    (inv : ScanInvariant a b a[r] p q j) :
    LomutoSpec a p r hr (lomutoScan a[r] n b q j c s hq hb) := by
  induction n generalizing b q j c s with
  | zero =>
    simp only [Nat.add_zero] at hend
    subst j
    have hbr : r < b.size := by omega
    rw [lomutoScan]
    refine ⟨(Array.swap_perm _ _).trans inv.perm,
      inv.swap_frame hq hbr, inv.lower, hq, ?_, ?_, ?_, hc, congrArg Nat.succ hs⟩
    · have same := inv.frame r (Or.inr le_rfl)
      rw [Array.getElem?_eq_getElem hbr, Array.getElem?_eq_getElem hr] at same
      simpa only [Array.getElem_swap_left] using Option.some.inj same
    · intro k hpk hkq
      change k < q at hkq
      simpa only [Array.getElem_swap_of_ne (by omega : k ≠ q) (by omega : k ≠ r)]
        using inv.low k hpk hkq (by omega)
    · intro k hqk hkr
      exact inv.swap_high hq hbr k hqk hkr
  | succ n ih =>
    have := inv.lower
    rw [lomutoScan]
    split
    · rename_i hle
      exact ih _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
        (inv.advance_low hq (by omega) hle)
    · rename_i hgt
      exact ih _ _ _ _ _ _ _ (by omega) (by omega) hs
        (inv.advance_high fun _ => Nat.lt_of_not_ge hgt)

/-! ## Public theorems -/

/-- The indexed loop returns a partition around the original rightmost key,
preserves the array outside the segment and performs exactly {lit}`r - p`
key comparisons and {lit}`q - p + 1` swap calls for returned index {lit}`q`. -/
theorem lomutoPartition_correct (a : Array Nat) (p r : Nat)
    (hpr : p ≤ r) (hr : r < a.size) :
    LomutoSpec a p r hr (lomutoPartition a p r hpr hr) := by
  apply lomutoScan_correct
  · omega
  · omega
  · omega
  · exact ⟨.rfl, le_rfl, fun _ _ => rfl, fun _ _ _ => by omega, fun _ _ _ => by omega⟩

/-- The segment itself is permuted, even when values also occur outside it. -/
theorem LomutoSpec.segment_perm {a : Array Nat} {p r : Nat} {hr : r < a.size}
    {out : LomutoResult} (h : LomutoSpec a p r hr out) :
    ((out.array.toList.drop p).take (r + 1 - p)).Perm
      ((a.toList.drop p).take (r + 1 - p)) := by
  have hpre : out.array.toList.take p = a.toList.take p := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_take]
    split
    · rw [Array.getElem?_toList, Array.getElem?_toList]
      exact h.frame i (.inl ‹_›)
    · rfl
  have hsuf : out.array.toList.drop (r + 1) = a.toList.drop (r + 1) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, List.getElem?_drop, Array.getElem?_toList, Array.getElem?_toList]
    exact h.frame _ (.inr (by omega))
  have perm := h.perm.toList
  rw [← List.take_append_drop p out.array.toList, ← List.take_append_drop p a.toList,
    hpre, List.perm_append_left_iff] at perm
  have hpr := Nat.le_trans h.lower h.upper
  rw [← List.take_append_drop (r + 1 - p) (out.array.toList.drop p),
    ← List.take_append_drop (r + 1 - p) (a.toList.drop p),
    List.drop_drop, List.drop_drop, show p + (r + 1 - p) = r + 1 from by omega,
    hsuf, List.perm_append_right_iff] at perm
  exact perm

end Chapter07
end CLRS
