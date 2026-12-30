import CLRSLean.FourthEdition.Chapter_09.Section_09_2_Selection_In_Expected_Linear_Time.PositionSelect

/-!
# Fixed schedules for randomized selection

The linear expected cost in Section 9.2 averages over fresh draws. Here a
quadratic bound holds on every path, even if the pivot schedule is adversarial
or the requested rank is out of bounds. Both bounds concern the same counter.
-/

namespace CLRS.Chapter09.PositionSelect

open Probability

private theorem charge_bound {xs : List Nat} {p fuel : Nat}
    (hf : xs.length ≤ fuel + 1) (r : Result)
    (hr : r.comparisons ≤ fuel * (fuel + 1)) :
    (charge (partition p xs) r).comparisons ≤ (fuel + 1) * (fuel + 2) := by
  have h := partition_correct p xs
  have hc := h.comparisons
  rw [h.scanned] at hc
  simp only [charge]
  nlinarith

private theorem branch_bound {k fuel p : Nat} {xs : List Nat} (hp : p ∈ xs)
    (hf : xs.length ≤ fuel + 1)
    (ih : ∀ {j : Nat} {ys : List Nat}, ys.length ≤ fuel →
      (program fuel j ys).All (fun r => r.comparisons ≤ fuel * (fuel + 1))) :
    (branch (program fuel) k xs p).All
      (fun r => r.comparisons ≤ (fuel + 1) * (fuel + 2)) := by
  have h := partition_correct p xs
  unfold branch
  dsimp only
  split
  · have hs := filter_length_lt_of_mem_false (fun y => decide (y < p)) hp (by simp)
    apply (ih (j := k) (ys := (partition p xs).low) (by rw [h.low]; omega)).bind
    exact fun r hr => charge_bound hf r hr
  · split
    · rw [Choices.bind, Choices.All]
      exact charge_bound hf ⟨some p, 0, 0⟩ (Nat.zero_le _)
    · have hs := filter_length_lt_of_mem_false (fun y => decide (p < y)) hp (by simp)
      apply (ih (j := k - ((partition p xs).low.length + (partition p xs).equal))
        (ys := (partition p xs).high) (by rw [h.high]; omega)).bind
      exact fun r hr => charge_bound hf r hr

private theorem program_bound {fuel k : Nat} {xs : List Nat} (hf : xs.length ≤ fuel) :
    (program fuel k xs).All (fun r => r.comparisons ≤ fuel * (fuel + 1)) := by
  induction fuel generalizing xs k with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      rw [program, Choices.All]
      intro i
      exact branch_bound (List.get_mem _ _) hf ih

/-- A bound on comparisons from the executed path, with no distributional assumptions. -/
theorem select_comparisons_le (s : Schedule) (k : Nat) (xs : List Nat) :
    (select s k xs).comparisons ≤ xs.length * (xs.length + 1) :=
  (program_bound (xs := xs) (k := k) le_rfl).run s 0

end CLRS.Chapter09.PositionSelect
