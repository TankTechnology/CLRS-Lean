import CLRSLean.FourthEdition.Chapter_26

open CLRS.Chapter27

example (A B : CLRS.Chapter04.SqMat ℤ 0) : (pMatMul ℤ 0 A B).value = A * B :=
  pMatMul_correct ℤ 0 A B

example (A B : Matrix (Fin 0) (Fin 0) ℤ) : (pMatMulPadded A B).value = 0 := by
  rw [pMatMulPadded_correct]
  ext i
  exact Fin.elim0 i

example (A B : Matrix (Fin 3) (Fin 3) ℤ) : (pMatMulPadded A B).value 2 2 = (A * B) 2 2 := by
  rw [pMatMulPadded_correct]
