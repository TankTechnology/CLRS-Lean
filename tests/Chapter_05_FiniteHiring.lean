import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_05

open CLRS.Chapter05.OnlineHiring

#assert_axioms probHireBest_gain
#assert_axioms optimalThreshold_iff

example : OptimalThreshold 1 1 := by
  rw [optimalThreshold_iff le_rfl le_rfl]
  simp

example : OptimalThreshold 2 1 ∧ ¬ OptimalThreshold 2 2 := by
  rw [optimalThreshold_iff (by decide : 1 ≤ 1) (by decide : 1 ≤ 2),
    optimalThreshold_iff (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)]
  norm_num [tailMass, harmonic, Finset.sum_range_succ]

example : OptimalThreshold 5 2 ∧ ¬ OptimalThreshold 5 1 := by
  rw [optimalThreshold_iff (by decide : 1 ≤ 2) (by decide : 2 ≤ 5),
    optimalThreshold_iff (by decide : 1 ≤ 1) (by decide : 1 ≤ 5)]
  norm_num [tailMass, harmonic, Finset.sum_range_succ]
