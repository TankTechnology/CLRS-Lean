import CLRSLean.FourthEdition.Chapter_09

open CLRS.Chapter09 CLRS.Chapter09.PositionSelect
open CLRS.Probability (Schedule)

private def first : Schedule := fun _ _ h => ⟨0, h⟩
private def last : Schedule := fun _ n _ => ⟨n-1, by omega⟩
private def repeated := [8,1,8,3,4]

-- The schedule can change the path. Both endpoint answers need a rank witness.
example (s : Schedule) :
    RankCertificate repeated 0 1 ∧ RankCertificate repeated 4 8 := by
  obtain ⟨x, _, hx, hxrank⟩ := CLRS.Chapter09.PositionSelect.select_success s
    (k := 0) (xs := repeated) (by decide)
  obtain ⟨y, _, hy, hyrank⟩ := CLRS.Chapter09.PositionSelect.select_success s
    (k := 4) (xs := repeated) (by decide)
  rw [select_erase] at hx hy
  have h1 : selectByRank? 0 repeated = some 1 := by rw [← select_erase first]; decide
  have h8 : selectByRank? 4 repeated = some 8 := by rw [← select_erase first]; decide
  rw [Option.some.inj (h1.symm.trans hx), Option.some.inj (h8.symm.trans hy)]
  exact ⟨hxrank, hyrank⟩

example : (select first 3 repeated).value = some 8 ∧
    (select last 3 repeated).value = some 8 ∧ (select last 5 repeated).value = none := by decide

-- The cutoff is 50. A 52-element input also leaves a short final group.
example : recursiveMedianOfMediansPivot? (List.range 52) = some 27 ∧
    ltCount 27 (List.range 52) = 27 ∧ gtCount 27 (List.range 52) = 24 := by native_decide

example : 10 * ltCount 27 (List.range 52) ≤ 7 * 52 + 12 ∧
    10 * gtCount 27 (List.range 52) ≤ 7 * 52 + 12 := by
  simpa using CLRS.Chapter09.recursiveMedianOfMediansPivot?_partition_size_bound
    (xs := List.range 52) (pivot := 27) (by native_decide)

example : ∃ x, recursiveMedianOfMediansSelect? 51 (List.range 52) = some x ∧
    RankCertificate (List.range 52) 51 x := by
  obtain ⟨x, h⟩ := CLRS.Chapter09.recursiveMedianOfMediansSelect?_isSome_of_lt
    (xs := List.range 52) (k := 51) (by decide)
  exact ⟨x, h, recursiveMedianOfMediansSelect?_correct h⟩

example : recursiveMedianOfMediansSelect? 52 (List.range 52) = none ∧
    recursiveMedianOfMediansSelect? 0 [] = none ∧
    recursiveMedianOfMediansSelect? 48 (List.range 49) = some 48 ∧
    recursiveMedianOfMediansSelect? 49 (List.range 50) = some 49 := by native_decide
