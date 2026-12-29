import CLRSLean.FourthEdition.Chapter_30

open CLRS.Chapter30 Polynomial

-- One padding boundary, two different coefficient sizes at the same capacity.
example (ω : ℚ) (p : ℚ[X]) :
    (fftMultiplyExecAt (k := 3) ω p p).work =
      (fftMultiplyExecAt (k := 3) ω (0 : ℚ[X]) 0).work := by
  rw [CLRS.Chapter30.fftMultiplyExecAt_work_exact, fftMultiplyExecAt_work_exact]

example : fftMultiplyExponent 2 = 2 ∧ fftMultiplyExponent 3 = 3 := by native_decide

example (ω : ℂ) (h : IsPrimitiveRoot ω (2 ^ fftMultiplyExponent 3)) :
    (fftMultiplyExecution 3 ω (X ^ 2) (X ^ 2)).value = X ^ 4 ∧
    (fftMultiplyExecution 3 ω 0 (X ^ 2)).value = 0 := by
  have hdeg : (X ^ 2 : ℂ[X]).degree < (↑(3 : ℕ) : WithBot ℕ) := by
    rw [degree_X_pow]
    norm_num
  constructor
  · rw [CLRS.Chapter30.fftMultiplyExecution_correct h _ _ hdeg hdeg, ← pow_add]
  · rw [fftMultiplyExecution_correct h _ _ (by rw [degree_zero]; exact WithBot.bot_lt_coe _) hdeg, zero_mul]

example : ¬ (X ^ 3 : ℚ[X]).degree < (↑(3 : ℕ) : WithBot ℕ) := by simp

example (ω : ℚ) (a : PowTwoVec ℚ 3) :
    (fftNetwork ω).eval a = iterativeRadix2FFT ω a ∧
    (fftNetwork (k := 3) ω).primitiveDepth = 6 ∧
    (fftNetwork (k := 3) ω).primitiveGateCount = 36 :=
  ⟨CLRS.Chapter30.fftNetwork_eval ω a,
   CLRS.Chapter30.fftNetwork_primitiveDepth ω, fftNetwork_primitiveGateCount ω⟩

example (ω : ℚ) : (fftNetwork (k := 0) ω).primitiveDepth = 0 :=
  fftNetwork_primitiveDepth ω
