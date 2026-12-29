import CLRSLean.FourthEdition.Chapter_09

/-! Test position-driven selection and the comparison counter with duplicates. -/

open CLRS.Probability (Schedule)
open CLRS.Chapter09 CLRS.Chapter09.PositionSelect

private def firstOffset : Schedule := fun _ _ h => ⟨0, h⟩
private def varied : Schedule := fun k n h => ⟨k % n, Nat.mod_lt k h⟩

example : partition 2 [9, 2, 4, 2, 1] = ⟨[1], 2, [9, 4], 5, 9⟩ := by decide

-- Offset zero samples 9, which is the largest element in this input.
example : select firstOffset 4 [9, 2, 4, 2, 1] = ⟨some 9, 5, 6⟩ := by decide

-- Fresh draws change the path but both copies of 2 have the expected rank.
example : select firstOffset 1 [9, 2, 4, 2, 1] = ⟨some 2, 9, 13⟩ := by decide
example : select varied 1 [9, 2, 4, 2, 1] = ⟨some 2, 14, 21⟩ := by decide
example : select varied 2 [9, 2, 4, 2, 1] = ⟨some 2, 14, 21⟩ := by decide
example : select varied 2 [5, 5, 5] = ⟨some 5, 3, 6⟩ := by decide
example : select varied 5 [9, 2, 4, 2, 1] = ⟨none, 5, 6⟩ := by decide
example : select varied 0 [] = ⟨none, 0, 0⟩ := by decide

example (s : Schedule) (xs : List Nat) (k : Nat) :
    (select s k xs).value = selectByRank? k xs := select_erase s k xs

example (xs : List Nat) (k : Nat) : expectedComparisons k xs ≤ 8 * xs.length :=
  expectedComparisons_linear k xs

-- A draw at the second level occurs on just one branch. Uniform draws
-- give the first leaf probability 1/2, even though there are three leaves.
private def uneven : CLRS.Probability.Choices Nat :=
  .pick 2 (by decide) fun i =>
    if i.val = 0 then .done 0 else .pick 2 (by decide) fun j => .done (j.val + 1)

example : uneven.run firstOffset 0 = 0 := by decide
example : uneven.mean (fun x => x) = 3 / 4 := by
  norm_num [uneven, CLRS.Probability.Choices.mean, Fin.sum_univ_succ]

example : ((program 3 5 [7, 7, 7]).expectation (fun o => o.scanned) : ℝ) ≤ 4 * 3 :=
  trace_scans 5 [7, 7, 7]

example : (program 1 0 [5]).expectation (fun o => o.scanned) = 1 := by
  rw [CLRS.Probability.Choices.expectation_eq_mean]
  decide +kernel
