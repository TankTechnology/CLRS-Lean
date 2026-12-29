import CLRSLean.FourthEdition.Chapter_30.Section_30_2_DFT_And_FFT.PolynomialMultiplication
import CLRSLean.FourthEdition.Chapter_30.Section_30_3_Efficient_FFT_Implementations

/-!
# Padded convolution on composed FFT networks

The two forward networks run in parallel. A pointwise multiplication layer
feeds the inverse network. A final layer scales by the inverse capacity.
The circuit model takes twiddles and the scale as constants. Padding, wire
permutations and reading back the polynomial use no arithmetic gates.
-/

namespace CLRS.Chapter30

open Polynomial

structure ConvolutionCircuit (K : Type*) (k : ℕ) where
  left : FFTNetwork K k
  right : FFTNetwork K k
  inverse : FFTNetwork K k
  scale : K

namespace ConvolutionCircuit
variable {K : Type*} {k : ℕ}

/-- Read both polynomials with zero extension up to the circuit capacity. -/
noncomputable def eval [Field K] (c : ConvolutionCircuit K k) (p q : K[X]) : K[X] :=
  let x := c.left.eval (coeffVector (2 ^ k) p)
  let y := c.right.eval (coeffVector (2 ^ k) q)
  let z := c.inverse.eval (pointwiseMul x y)
  vectorToPolynomial (scaleVectorExec c.scale z).value

/-- Count each stored network and one multiplication per lane in each extra layer. -/
def gates (c : ConvolutionCircuit K k) : ℕ :=
  c.left.primitiveGateCount + c.right.primitiveGateCount + 2 ^ k +
    c.inverse.primitiveGateCount + 2 ^ k

def depth (c : ConvolutionCircuit K k) : ℕ :=
  max c.left.primitiveDepth c.right.primitiveDepth + 1 + c.inverse.primitiveDepth + 1

def build [Field K] (k : ℕ) (ω : K) : ConvolutionCircuit K k :=
  ⟨fftNetwork ω, fftNetwork ω, fftNetwork ω⁻¹, ((2 ^ k : ℕ) : K)⁻¹⟩

/-- Swapping the three recursive transforms for circuits preserves every output,
independently of the root and operand degrees. -/
theorem eval_eq [Field K] (ω : K) (p q : K[X]) :
    (build k ω).eval p q = (fftMultiplyExecAt (k := k) ω p q).value := by
  simp only [eval, build, fftNetwork_eval, iterativeRadix2FFT_eq_recursiveFFT]
  rfl

/-- Padded multiplication and its two structural costs use the very same circuit. -/
theorem product_spec [Field K] [CharZero K] {n : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω (2 ^ fftMultiplyExponent n))
    (p q : K[X]) (hp : p.degree < n) (hq : q.degree < n) :
    let stages := fftMultiplyExponent n
    let c := build stages ω
    c.eval p q = p * q ∧
    c.gates = 9 * stages * 2 ^ (stages - 1) + 2 * 2 ^ stages ∧
    c.depth = 4 * stages + 2 := by
  dsimp only
  refine ⟨(eval_eq ω p q).trans (fftMultiplyExecution_correct hω p q hp hq), ?_, ?_⟩
  · simp only [gates, build, fftNetwork_primitiveGateCount]
    ring
  · simp only [depth, build, fftNetwork_primitiveDepth, max_self]
    omega

end ConvolutionCircuit
end CLRS.Chapter30
