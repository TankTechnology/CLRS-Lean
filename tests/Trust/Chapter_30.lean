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

universe depthU1

-- §30.2
#assert_axioms CLRS.Chapter30.fftMultiplyExecAt_work_exact
example :
    ∀ {K : Type depthU1} [Field K] {k : ℕ} (omega : K) (p q : Polynomial K),
      (CLRS.Chapter30.fftMultiplyExecAt (k := k) omega p q).work = CLRS.Chapter30.radix2FFTMultiplyWork k :=
  CLRS.Chapter30.fftMultiplyExecAt_work_exact

-- §30.2
#assert_axioms CLRS.Chapter30.fftMultiplyExecution_correct
example :
    ∀ {K : Type depthU1} [Field K] [CharZero K] {n : ℕ} {omega : K},
      IsPrimitiveRoot omega (2 ^ CLRS.Chapter30.fftMultiplyExponent n) →
        ∀ (p q : Polynomial K),
          p.degree < ↑n → q.degree < ↑n → (CLRS.Chapter30.fftMultiplyExecution n omega p q).value = p * q :=
  CLRS.Chapter30.fftMultiplyExecution_correct

-- §30.3
#assert_axioms CLRS.Chapter30.fftNetwork_eval
example :
    ∀ {K : Type depthU1} [Ring K] {k : ℕ} (omega : K) (a : CLRS.Chapter30.PowTwoVec K k),
      (CLRS.Chapter30.fftNetwork omega).eval a = CLRS.Chapter30.iterativeRadix2FFT omega a :=
  CLRS.Chapter30.fftNetwork_eval

-- §30.3
#assert_axioms CLRS.Chapter30.fftNetwork_primitiveDepth
example :
    ∀ {K : Type depthU1} [Monoid K] {k : ℕ} (omega : K),
      (CLRS.Chapter30.fftNetwork (k := k) omega).primitiveDepth = 2 * k :=
  CLRS.Chapter30.fftNetwork_primitiveDepth

-- §30.3
#assert_axioms CLRS.Chapter30.ConvolutionCircuit.product_spec
example :
    ∀ {K : Type*} [Field K] [CharZero K] {n : ℕ} {ω : K},
      IsPrimitiveRoot ω (2 ^ CLRS.Chapter30.fftMultiplyExponent n) →
        ∀ (p q : Polynomial K),
          p.degree < ↑n →
            q.degree < ↑n →
              have stages := CLRS.Chapter30.fftMultiplyExponent n;
              have c := CLRS.Chapter30.ConvolutionCircuit.build stages ω;
              c.eval p q = p * q ∧
                c.gates = 9 * stages * 2 ^ (stages - 1) + 2 * 2 ^ stages ∧ c.depth = 4 * stages + 2 :=
  CLRS.Chapter30.ConvolutionCircuit.product_spec
