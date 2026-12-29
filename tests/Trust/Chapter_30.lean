import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_30

/-! # Chapter 30 flagship trust surface -/

#check CLRS.Chapter30.recursiveFFT_eq_dft
#check CLRS.Chapter30.complexFFTMultiply_correct
#check CLRS.Chapter30.iterativeRadix2FFTTotalWork_bigTheta

#assert_axioms CLRS.Chapter30.recursiveFFT_eq_dft
#assert_axioms CLRS.Chapter30.complexFFTMultiply_correct
#assert_axioms CLRS.Chapter30.iterativeRadix2FFTTotalWork_bigTheta

example : CLRS.Chapter30.dft (-1 : ℚ) ![(3 : ℚ), 5] = ![(8 : ℚ), -2] := by
  funext k
  fin_cases k <;> norm_num [CLRS.Chapter30.dft, CLRS.Chapter30.powerPoints,
    Fin.sum_univ_succ]

#assert_axioms CLRS.Chapter30.iterativeRadix2FFT_eq_dft

example {K : Type} [Field K] [CharZero K] {k : Nat}
    {ω : K} (hω : IsPrimitiveRoot ω (2 ^ k)) (a : CLRS.Chapter30.PowTwoVec K k) :
    CLRS.Chapter30.iterativeRadix2FFT ω a = CLRS.Chapter30.dft ω a :=
  CLRS.Chapter30.iterativeRadix2FFT_eq_dft hω a

universe u

-- §30.1 Representing polynomials
#assert_axioms CLRS.Chapter30.coeffVector_vectorToPolynomial
open CLRS.Chapter30 in
example {K : Type u} [Semiring K] {n : ℕ} (a : CoeffVector K n) :
    coeffVector n (vectorToPolynomial a) = a :=
  CLRS.Chapter30.coeffVector_vectorToPolynomial a

-- §30.2 The DFT and FFT
#assert_axioms CLRS.Chapter30.idft_dft
open CLRS.Chapter30 in
example {K : Type u} [Field K] [CharZero K] {n : ℕ} :
    0 < n →
      ∀ {omega : K},
        IsPrimitiveRoot omega n →
          ∀ (a : CoeffVector K n),
            idft omega (dft omega a) = a :=
  CLRS.Chapter30.idft_dft
