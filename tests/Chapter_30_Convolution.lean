import CLRSLean.FourthEdition.Chapter_30.Section_30_3_Efficient_FFT_Implementations.Convolution
import CLRSLean.Audit.Axioms
open CLRS.Chapter30 Polynomial
#assert_axioms CLRS.Chapter30.ConvolutionCircuit.product_spec

example (ω : ℂ) (h : IsPrimitiveRoot ω (2 ^ fftMultiplyExponent 3)) :
    let c := ConvolutionCircuit.build (fftMultiplyExponent 3) ω
    c.eval (X^2) X = X^2 * X ∧ c.eval 0 X = 0 ∧ c.gates = 124 ∧ c.depth = 14 := by
  have hx : (X : ℂ[X]).degree < (↑(3 : ℕ) : WithBot ℕ) := by rw [degree_X]; norm_num
  have hx2 : (X ^ 2 : ℂ[X]).degree < (↑(3 : ℕ) : WithBot ℕ) := by rw [degree_X_pow]; norm_num
  have hz : (0 : ℂ[X]).degree < (↑(3 : ℕ) : WithBot ℕ) := by
    rw [degree_zero]
    exact WithBot.bot_lt_coe _
  obtain ⟨v, g, d⟩ := CLRS.Chapter30.ConvolutionCircuit.product_spec h _ _ hx2 hx
  exact ⟨v, (ConvolutionCircuit.product_spec h _ _ hz hx).1.trans (zero_mul _),
    g.trans (by native_decide), d.trans (by native_decide)⟩

example : ¬ IsPrimitiveRoot (1 : ℚ) 8 := by
  intro h
  have := h.dvd_of_pow_eq_one 1 (by simp)
  omega
