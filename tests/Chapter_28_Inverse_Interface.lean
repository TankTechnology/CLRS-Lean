import CLRSLean.FourthEdition.Chapter_28

open Matrix CLRS.Chapter28

-- Pivoting, a nontrivial triangular solve, a failed pivot after elimination,
-- and the zero-dimensional identity.
private def swapped := !![(0 : ℚ), 1; 1, 0]
private def triangular := !![(2 : ℚ), 1; 0, 1]
private def singular := !![(1 : ℚ), 2; 2, 4]
private def empty : Matrix (Fin 0) (Fin 0) ℚ := 1

#guard (inverseWithCost swapped).2 == 22
example : (inverseWithCost swapped).1 = some swapped := by
  rw [(inverseWithCost_correct _ (by norm_num [swapped, Matrix.det_fin_two])).1]
  congr 1
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swapped, Matrix.mul_apply, Fin.sum_univ_two]
example : (inverseWithCost triangular).1 = some !![(1/2 : ℚ), -1/2; 0, 1] := by
  rw [(inverseWithCost_correct _ (by norm_num [triangular, Matrix.det_fin_two])).1]
  congr 1
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [triangular, Matrix.mul_apply, Fin.sum_univ_two]
example : inverseWithCost singular = (none, (lupDecomposeWithCost 2 singular).work) :=
  inverseWithCost_failure _ (by norm_num [singular, Matrix.det_fin_two])
example : (inverseWithCost empty).2 = 0 := by decide
example : (inverseWithCost empty).1 = some empty := by
  simpa [empty] using (inverseWithCost_correct empty (by simp [empty])).1
