import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_04

open CLRS.Chapter04.MatrixExecution

#assert_axioms crop_mul_pad
#assert_axioms padded_mul_correct
#assert_axioms padded_strassen_correct
#assert_axioms padded_mul_bounds
#assert_axioms padded_strassen_bounds
#assert_axioms padded_copies_le

example : paddedSize 1 = 1 ∧ paddedSize 4 = 4 ∧ paddedSize 5 = 8 := by decide

private def A : Matrix (Fin 3) (Fin 3) ℤ := !![1,2,0; 0,1,3; 4,0,1]
private def B : Matrix (Fin 3) (Fin 3) ℤ := !![2,0,1; 1,3,0; 0,2,4]
private def C : Matrix (Fin 3) (Fin 3) ℤ := !![4,6,1; 1,9,12; 8,2,8]

private theorem product : A * B = C := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, B, C, Matrix.mul_apply, Fin.sum_univ_succ]

example : (paddedRun (mulWithCost ℤ) A B).value = C :=
  (padded_mul_correct A B).trans product

example : (paddedRun (strassenWithCost ℤ) A B).value = C :=
  (padded_strassen_correct A B).trans product

example : (paddedRun (strassenWithCost ℤ) A B).copies = 41 := by decide +kernel

example : (paddedRun (mulWithCost ℤ) (0 : Matrix (Fin 0) (Fin 0) ℤ) 0).work = 0 ∧
    (paddedRun (strassenWithCost ℤ) (0 : Matrix (Fin 0) (Fin 0) ℤ) 0).copies = 0 := by
  decide

example : ((paddedRun (strassenWithCost ℤ) A B).work : ℝ) ≤
    49 * (3 : ℝ) ^ Real.logb 2 7 := (padded_strassen_bounds A B).2

#assert_axioms paddedSize_least
#assert_axioms paddedSize_bounds

example : (paddedRun (mulWithCost ℤ) (1 : Matrix (Fin 1) (Fin 1) ℤ) 1).work = 1 ∧
    (paddedRun (strassenWithCost ℤ) (1 : Matrix (Fin 4) (Fin 4) ℤ) 1).copies = 48 ∧
    (paddedRun (mulWithCost ℤ) (1 : Matrix (Fin 5) (Fin 5) ℤ) 1).copies = 153 := by
  decide +kernel
