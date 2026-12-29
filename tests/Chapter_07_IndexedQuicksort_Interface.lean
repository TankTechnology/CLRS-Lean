import CLRSLean.FourthEdition.Chapter_07

/-! Indexed quicksort on slices, including repeated keys and fresh draws. -/

open CLRS.Chapter07 CLRS.Chapter07.Indexed

private def firstOffset : Schedule := fun _ _ h => ⟨0, h⟩
private def varied : Schedule := fun k n h => ⟨k % n, Nat.mod_lt k h⟩

example : sort varied #[9] 1 0 = ⟨#[9], 0, 0⟩ := by decide
example : sort varied #[9] 0 1 = ⟨#[9], 0, 0⟩ := by decide

-- The right call must keep the completed left result and both sentinels.
example : sort varied #[99, 2, 8, 1, 2, 4, 77] 1 5 =
    ⟨#[99, 1, 2, 2, 4, 8, 77], 6, 10⟩ := by decide

-- Both runs choose zero at the root. Fresh choices below it change the cost.
example : sort firstOffset #[1, 2, 3, 4, 5] 0 5 =
    ⟨#[1, 2, 3, 4, 5], 10, 8⟩ := by decide
example : sort varied #[1, 2, 3, 4, 5] 0 5 =
    ⟨#[1, 2, 3, 4, 5], 8, 7⟩ := by decide

example (a : Array Nat) (s : Schedule) (lo n : Nat) (hb : lo + n ≤ a.size) :
    segment (sort s a lo n hb).array lo n = quickSort (segment a lo n) :=
  sort_erase s hb

example : sort firstOffset #[3, 3, 3, 3] 0 4 = ⟨#[3, 3, 3, 3], 6, 12⟩ := by decide

-- Duplicate sentinels are permitted outside the distinct active segment.
example : (program 3 #[1, 3, 2, 1, 1] 1 3).mean (fun o => o.comparisons) = 8 / 3 := by
  rw [program_mean_comparisons _ le_rfl (by decide) (by decide)]
  norm_num [expectedComparisons, CLRS.Chapter07.harmonic]

-- Two-way partition has a different law on equal keys.
example : (program 3 #[1, 1, 1] 0 3).mean (fun o => o.comparisons) = 3 := by
  rw [mean_equal_keys 1 (by decide) (by decide)]
  norm_num

-- The original qualified API and the shared probability API agree.
example (t : CLRS.Chapter07.Indexed.Choices Nat) (s : CLRS.Probability.Schedule) :
    CLRS.Chapter07.Indexed.Choices.run s 0 t = CLRS.Probability.Choices.run s 0 t := rfl
