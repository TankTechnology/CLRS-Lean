import CLRSLean.FourthEdition.Chapter_05

open CLRS.Chapter05

example : uniformPermutationExpectedHires 0 = 0 := by
  rw [hiringExpectationBridge 0, expectedHires_eq_harmonic]
  norm_num [CLRS.Chapter05.harmonic]

example : uniformPermutationExpectedHires 2 = 3 / 2 := by
  rw [hiringExpectationBridge 2, expectedHires_eq_harmonic]
  norm_num [CLRS.Chapter05.harmonic, Finset.sum_range_succ]

example : expectedHiresByIndicators 2 = uniformPermutationExpectedHires 2 := by
  rw [expectedHiresByIndicators_eq_harmonic, hiringExpectationBridge 2, expectedHires_eq_harmonic]

open CLRS.Probability in
example : fintypeExpect (fun π : Equiv.Perm (Fin 1) =>
    ∑ i : Fin 1, CLRS.Chapter05.indicator (π i = i)) = 1 :=
  expectedFixedPoints_eq_one (n := 1) (by decide)

example : expectedHiresByIndicators 0 = 0 := by
  rw [expectedHiresByIndicators_eq_harmonic]
  norm_num [CLRS.Chapter05.harmonic]

-- The expected fixed-point count needs a nonempty carrier.
open CLRS.Probability in
example : fintypeExpect (fun π : Equiv.Perm (Fin 0) =>
    ∑ i : Fin 0, CLRS.Chapter05.indicator (π i = i)) = 0 := by
  simp [fintypeExpect]
