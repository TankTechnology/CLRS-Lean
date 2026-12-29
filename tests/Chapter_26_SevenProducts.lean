import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_Parallel_Matrix_Multiplication.SevenProducts

open CLRS.Chapter04 CLRS.Chapter27.ParallelProduct
#assert_axioms CLRS.Chapter27.ParallelProduct.spec

example : run ℤ 0 (-3 : ℤ) (2 : ℤ) = ⟨(-6 : ℤ), 1, 1⟩ := rfl

private def left : SqMat ℤ 1 := !![(1 : ℤ),2;3,4]
private def right : SqMat ℤ 1 := !![(0 : ℤ),5;6,1]

example : run ℤ 1 left right = ⟨!![(12 : ℤ),7;24,19],31,22⟩ := by
  rw [spec]
  congr 1
  change (!![(1 : ℤ),2;3,4] * !![(0 : ℤ),5;6,1] : Matrix (Fin 2) (Fin 2) ℤ) = !![12,7;24,19]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

#assert_axioms CLRS.Chapter27.ParallelProduct.padded_spec
example (A B : Matrix (Fin 3) (Fin 3) ℤ) : padded A B = ⟨A * B, 349, 79⟩ := by
  rw [padded_spec, show Nat.clog 2 3 = 2 by decide]
  rfl
