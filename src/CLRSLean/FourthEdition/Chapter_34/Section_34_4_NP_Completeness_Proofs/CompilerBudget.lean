import CLRSLean.FourthEdition.Chapter_34.Section_34_4_NP_Completeness_Proofs

/-!
# Joint size and step bound for the Cook–Levin compiler

The two intermediate streams use a two-symbol code. The polynomial below
pays for the stored compiler run, the packed and unpacked output lengths,
and a separate audit of the reverse-decoder cost. The additional audit is
a conservative charge. The compiler already includes decoding.
-/
noncomputable section
namespace CLRS.Chapter34.Turing.CookLevin
open PolyBuilder
variable {Γ : Type} {L : Language Γ}

/-- Raw concatenation before the final decoder runs. -/
def packed (W : VerifierWitness L) (x : List Γ) : List UnaryFrameSym :=
  fixedPairEncode circuitSymPairEncode (verifierCircuitPoolPrefix W x) ++
    fixedPairEncode circuitSymPairEncode (verifierCircuitBodyGateStream W x)

theorem packed_eq (W : VerifierWitness L) (x : List Γ) :
    packed W x = fixedPairEncode circuitSymPairEncode (cookLevinMap W x) := by
  rw [packed, ← fixedPairEncode_append, ← compileVerifierBodyScript_gateStream_eq,
    verifierCircuitPoolPrefix_append_body]
  rfl

theorem packed_length (W : VerifierWitness L) (x : List Γ) :
    (packed W x).length = 2 * (cookLevinMap W x).length := by
  rw [packed_eq]
  generalize cookLevinMap W x = ys
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rw [fixedPairEncode_cons, List.length_append, ih, List.length_cons]
    simp
    omega

/-- An incomplete final symbol has no mate and contributes no decoded letter. -/
theorem decode_trailing (ys : List CircuitSym) (s : UnaryFrameSym) :
    fixedPairDecode circuitSymPairDecode
      (fixedPairEncode circuitSymPairEncode ys ++ [s]) = ys := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    simp only [fixedPairEncode_cons, List.cons_append, List.nil_append,
      fixedPairDecode, circuitSymPairDecode_encode, ih]

def compilerBudget (W : VerifierWitness L) : Polynomial ℕ :=
  (cookLevinMap_computableInPolyTime W).time + 7 * verifierCircuitEncodingBound W + 2

/-- Use the actual time witness and the emitted word of the same compiler.
The bound is uniform in the source word for each fixed verifier. -/
theorem circuit_budget (W : VerifierWitness L) (x : List Γ) :
    let machine := cookLevinMap_computableInPolyTime W
    let y := fixedPairDecode circuitSymPairDecode (packed W x)
    y = cookLevinMap W x ∧ (y ∈ GeneralCircuitSAT ↔ x ∈ L) ∧
      (machine.outputsFun x).steps + (packed W x).length + y.length +
        fixedPairDecodeSteps (packed W x) ≤ (compilerBudget W).eval x.length := by
  have he : fixedPairDecode circuitSymPairDecode (packed W x) = cookLevinMap W x := by
    rw [packed_eq, fixedPairDecode_encode _ _ circuitSymPairDecode_encode]
  dsimp only
  rw [he]
  refine ⟨rfl, cookLevinMap_mem_generalCircuitSAT_iff W x, ?_⟩
  have ht : ((cookLevinMap_computableInPolyTime W).outputsFun x).steps ≤
      (cookLevinMap_computableInPolyTime W).time.eval x.length :=
    ((cookLevinMap_computableInPolyTime W).outputsFun x).steps_le_m
  have hlen := cookLevinMap_length_le W x
  have hdecode := fixedPairDecodeSteps_le (packed W x)
  have hpack := packed_length W x
  simp only [compilerBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

end CLRS.Chapter34.Turing.CookLevin
