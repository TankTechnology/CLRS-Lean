import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_07

open CLRS.Chapter07.Indexed

#assert_axioms program_mean_by_key
#assert_axioms mean_perm
#assert_axioms program_mean_grouped
#assert_axioms keyMean_distinct
#assert_axioms keyMean_constant

example : (program 3 #[1,1,2] 0 3).mean (fun r => r.comparisons) = 7 / 3 := by
  rw [program_mean_by_key 3 le_rfl (by decide)]
  decide +kernel

example : (program 3 #[1,2,2] 0 3).mean (fun r => r.comparisons) = 3 := by
  rw [program_mean_by_key 3 le_rfl (by decide)]
  decide +kernel

example : (program 3 #[91,1,1,2,92] 1 3).mean (fun r => r.comparisons) =
    (program 3 #[2,1,1] 0 3).mean (fun r => r.comparisons) := by
  exact mean_perm (by decide) (by decide) (by decide)

example : leftKeys [1,1,2] 1 = [1] ∧ rightKeys [1,1,2] 1 = [2] := by decide

example : keyMean 3 [2,1,3] = CLRS.Chapter07.expectedComparisons 3 :=
  keyMean_distinct [2,1,3] (by decide)

example : keyMean 4 [9,9,9,9] = 6 := by
  change keyMean 4 (List.replicate 4 9) = _
  rw [keyMean_constant]
  norm_num
