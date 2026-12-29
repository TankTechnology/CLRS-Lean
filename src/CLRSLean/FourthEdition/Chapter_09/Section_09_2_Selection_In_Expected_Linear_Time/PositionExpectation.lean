import CLRSLean.FourthEdition.Chapter_09.Section_09_2_Selection_In_Expected_Linear_Time.PositionSelect
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time.Randomized_Select
import CLRSLean.Probability.Traces

/-!
# Expected work of RANDOMIZED-SELECT by position

The actual code samples from the original list, whereas the recurrence samples
from its sorted copy. A permutation preserves the sum of any function of
the pivot value. This counts repeated keys with the correct multiplicities
without assigning them distinct mathematical ranks.
-/

namespace CLRS.Chapter09.PositionSelect

open Probability

private theorem sum_get (xs : List Nat) (f : Nat → ℝ) :
    (∑ i : Fin xs.length, f (xs.get i)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ xs.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- An average over positions equals the corresponding average over ranks.
No distinctness hypothesis is needed. -/
theorem position_average_eq_rank (xs : List Nat) (f : Nat → ℝ) :
    (∑ i : Fin xs.length, f (xs.get i)) / xs.length =
      Probability.expect xs.length (fun i =>
        match selectByRank? i xs with
        | none => 0
        | some x => f x) := by
  unfold Probability.expect
  congr 1
  rw [sum_get, ← ((sortedCopy_perm xs).map f).sum_eq, ← sum_get]
  conv => rhs; arg 1; rw [← (sortedCopy_perm xs).length_eq]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [selectByRank?, List.getElem?_eq_getElem i.isLt]
  rfl

private noncomputable def continuation (fuel k : Nat) (xs : List Nat) (p : Nat) : ℝ :=
  if k < ltCount p xs then
    randomizedSelectExpectedCostFuel fuel 1 k (xs.filter fun y => decide (y < p))
  else if k < leCount p xs then 0
  else randomizedSelectExpectedCostFuel fuel 1 (k - leCount p xs)
    (xs.filter fun y => decide (p < y))

private theorem mean_charge (b : Partition) (t : Choices Result) :
    ((t.bind fun r => .done (charge b r)).mean (fun o => o.scanned) : ℝ) =
      b.scanned + (t.mean (fun o => o.scanned) : ℝ) := by
  rw [Choices.mean_bind]
  simp only [Choices.mean, charge, Nat.cast_add]
  rw [Choices.mean_add_const]
  push_cast
  rfl

private theorem mean_branch (fuel k : Nat) (xs : List Nat) (p : Nat)
    (ih : ∀ j ys, ((program fuel j ys).mean (fun o => o.scanned) : ℝ) =
      randomizedSelectExpectedCostFuel fuel 1 j ys) :
    ((branch (program fuel) k xs p).mean (fun o => o.scanned) : ℝ) =
      xs.length + continuation fuel k xs p := by
  have h := partition_correct p xs
  unfold branch continuation
  dsimp only
  rw [mean_charge, h.scanned, h.threshold, h.low, h.high]
  unfold ltCount
  split
  · rw [ih]
  · split
    · simp [Choices.mean]
    · rw [ih]

/-- Exact equality with the existing state-dependent recurrence for one scan
per inspected key. This identifies the cost on the executed choice tree. -/
theorem mean_scanned (fuel k : Nat) (xs : List Nat) :
    ((program fuel k xs).mean (fun o => o.scanned) : ℝ) =
      randomizedSelectExpectedCostFuel fuel 1 k xs := by
  induction fuel generalizing k xs with
  | zero => simp [program, Choices.mean, randomizedSelectExpectedCostFuel]
  | succ fuel ih =>
    cases xs with
    | nil => simp [program, Choices.mean, randomizedSelectExpectedCostFuel]
    | cons x xs =>
      rw [program, Choices.mean, randomizedSelectExpectedCostFuel_succ]
      rw [Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
      simp only [mean_branch fuel k _ _ ih, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
      rw [add_div, mul_div_cancel_left₀ _ (by simp; positivity),
        position_average_eq_rank (x :: xs) (continuation fuel k (x :: xs))]
      rfl

noncomputable def expectedScans (k : Nat) (xs : List Nat) : ℝ :=
  ((program xs.length k xs).mean (fun r => r.scanned) : ℚ)

noncomputable def expectedComparisons (k : Nat) (xs : List Nat) : ℝ :=
  ((program xs.length k xs).mean (fun r => r.comparisons) : ℚ)

theorem expectedScans_le_majorizer (k : Nat) (xs : List Nat) :
    expectedScans k xs ≤ randSelectExpectedCost 1 xs.length := by
  unfold expectedScans
  rw [mean_scanned]
  simpa using randomizedSelectExpectedCost_le_randSelectExpectedCost xs.length 1 k xs

/-- At most four expected inspections per input occurrence. -/
theorem expectedScans_linear (k : Nat) (xs : List Nat) :
    expectedScans k xs ≤ 4 * xs.length := by
  exact (expectedScans_le_majorizer k xs).trans (by
    simpa using randSelectExpectedCost_le 1 (by norm_num) xs.length)

/-- The three-way split tests fewer-than first, then greater-than if necessary,
so at most eight expected binary key comparisons per input occurrence suffice. -/
theorem expectedComparisons_linear (k : Nat) (xs : List Nat) :
    expectedComparisons k xs ≤ 8 * xs.length := by
  have h := program_correct (k := k) (xs := xs) le_rfl
  have h' : expectedComparisons k xs ≤ 2 * expectedScans k xs := by
    unfold expectedComparisons expectedScans
    have bound := h.mean_le_mul (f := fun o => o.comparisons) (g := fun o => o.scanned)
      (c := 2) (fun _ ho => by exact_mod_cast ho.comparisons)
    exact_mod_cast bound
  linarith [expectedScans_linear k xs]

/-- Sum over actual position histories. Equal keys at different offsets keep
their separate probabilities, including for a rank outside the list. -/
theorem trace_scans (k : Nat) (xs : List Nat) :
    ((program xs.length k xs).expectation (fun o => o.scanned) : ℝ) ≤ 4 * xs.length := by
  rw [Probability.Choices.expectation_eq_mean]
  exact expectedScans_linear k xs

end CLRS.Chapter09.PositionSelect
