import CLRSLean.FourthEdition.Chapter_07

open CLRS.Chapter07 CLRS.Chapter07.Indexed

-- A short path and a longer path both produce 7. Their combined mass is 3/4.
private def repeated : CLRS.Probability.Choices Nat :=
  .pick 2 (by decide) fun i =>
    if i.val = 0 then .done 7 else .pick 2 (by decide) fun j => .done (7 + j.val)

example : repeated.expectation (fun x => if x = 7 then 1 else 0) = 3 / 4 := by
  rw [CLRS.Probability.Choices.expectation_eq_mean]
  norm_num [repeated, Choices.mean, Fin.sum_univ_succ]

example : (∑ p : repeated.Trace, repeated.weight p) = 1 := repeated.weight_sum

example (p : repeated.Trace) :
    ∃ s : Schedule, repeated.record s 5 = p ∧ repeated.run s 5 = repeated.outcome p :=
  repeated.replay p 5

example : (program 3 #[1, 3, 2, 1, 1] 1 3).expectation (fun o => o.comparisons) = 8 / 3 := by
  rw [trace_comparisons _ le_rfl (by decide) (by decide)]
  norm_num [expectedComparisons, CLRS.Chapter07.harmonic]

example : (program 3 #[4, 4, 4] 0 3).expectation (fun o => o.comparisons) = 3 := by
  rw [CLRS.Probability.Choices.expectation_eq_mean, mean_equal_keys 4 (by decide) (by decide)]
  norm_num
