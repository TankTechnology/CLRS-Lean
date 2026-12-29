import CLRSLean.FourthEdition.Chapter_30

namespace CLRS.Chapter30

example (a : PowTwoVec ℚ 0) : iterativeRadix2FFT 1 a = dft 1 a :=
  iterativeRadix2FFT_eq_dft (by simp [IsPrimitiveRoot.one_right_iff]) a

example (a : PowTwoVec ℚ 1) : iterativeRadix2FFT (-1) a = dft (-1) a :=
  iterativeRadix2FFT_eq_dft (IsPrimitiveRoot.neg_one 0 (by norm_num)) a

-- The stored circuit uses a constant twiddle, one shared product and two additions.
example : (fftNetwork (k := 1) (-1 : ℚ)).primitiveGateCount = 3 := by
  simpa using fftNetwork_primitiveGateCount (k := 1) (-1 : ℚ)

-- The functional arithmetic schedule also charges the twiddle update.
example (a : PowTwoVec ℚ 1) :
    (iterativeRadix2FFTExec (-1) a).arithmeticWork = 4 := by
  simpa using iterativeRadix2FFTExec_arithmeticWork (-1) a

end CLRS.Chapter30

-- The specified coefficient count preserves final zero entries.
example : CLRS.Chapter30.coeffVector 3
    (CLRS.Chapter30.vectorToPolynomial ![(1 : ℚ), 0, 0]) = ![(1 : ℚ), 0, 0] :=
  CLRS.Chapter30.coeffVector_vectorToPolynomial _

example : CLRS.Chapter30.coeffVector 3
    (CLRS.Chapter30.vectorToPolynomial ![(3 : ℚ), 0, 0]) = ![(3 : ℚ), 0, 0] :=
  CLRS.Chapter30.coeffVector_vectorToPolynomial _

example (a : CLRS.Chapter30.CoeffVector ℚ 0) :
    CLRS.Chapter30.coeffVector 0 (CLRS.Chapter30.vectorToPolynomial a) = a :=
  CLRS.Chapter30.coeffVector_vectorToPolynomial _
