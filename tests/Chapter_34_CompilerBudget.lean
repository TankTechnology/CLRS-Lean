import CLRSLean.FourthEdition.Chapter_34.Section_34_4_NP_Completeness_Proofs.CompilerBudget
import CLRSLean.Audit.Axioms
open CLRS.Chapter34.Turing.CookLevin CLRS.Chapter34.Turing.PolyBuilder

#assert_axioms CLRS.Chapter34.Turing.CookLevin.circuit_budget
#assert_axioms CLRS.Chapter34.Turing.CookLevin.decode_trailing

example {Γ : Type} {L : CLRS.Chapter34.Language Γ} (W : VerifierWitness L) :
    ((cookLevinMap_computableInPolyTime W).outputsFun []).steps + (packed W []).length ≤
      (compilerBudget W).eval 0 := by
  have h := (circuit_budget W []).2.2
  rw [List.length_nil] at h
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)

example : fixedPairDecode circuitSymPairDecode
    (fixedPairEncode circuitSymPairEncode [.inputMark, .endMark] ++ [.separator]) =
      [.inputMark, .endMark] := decode_trailing _ _
