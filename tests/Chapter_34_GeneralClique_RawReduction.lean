import CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.GeneralClique.OccurrenceReduction.Encoding

namespace CLRS.Chapter34

#check noCliqueInstance
#check noCliqueInstance_wellFormed
#check noCliqueInstance_not_hasClique
#check guardedOccurrenceCliqueInstance
#check guardedOccurrenceCliqueInstance_eq_of_threeCNF
#check guardedOccurrenceCliqueInstance_not_wellFormed_of_not_threeCNF
#check threeCNFToGeneralCliqueMap
#check threeCNFToGeneralCliqueMap_mem_iff
#check threeCNFToGeneralCliqueMap_length

private def oneClause : CNF := [[Literal.pos 0]]

private def tooWide : CNF :=
  [[Literal.pos 0, Literal.pos 1, Literal.pos 2, Literal.pos 3]]

example : threeCNFToGeneralCliqueMap (encCNF oneClause) =
    encodeCliqueInstance (occurrenceCliqueInstance oneClause) := by
  native_decide

example : threeCNFToGeneralCliqueMap (encCNF tooWide) =
    encodeCliqueInstance (guardedOccurrenceCliqueInstance tooWide) := by
  native_decide

end CLRS.Chapter34

namespace CLRS.Chapter34

example (input : List CNFSym) :
    (threeCNFToGeneralCliqueMap input ∈ GeneralCLIQUE ↔ input ∈ ThreeCNFSat) ∧
    (threeCNFToGeneralCliqueMap input).length ≤ 64 * (input.length + 1) ^ 3 :=
  ⟨threeCNFToGeneralCliqueMap_mem_iff input, threeCNFToGeneralCliqueMap_length input⟩

example : threeCNFToGeneralCliqueMap (encCNF oneClause) ∈ GeneralCLIQUE := by
  apply (threeCNFToGeneralCliqueMap_mem_iff _).mpr
  change IsThreeCNF _ ∧ CnfSatisfiable _
  rw [decodeCNF_encCNF]
  exact ⟨by simp [IsThreeCNF, oneClause],
    ⟨fun _ => true, by simp [evalCNF, evalClause, evalLit, oneClause]⟩⟩

example : threeCNFToGeneralCliqueMap (encCNF tooWide) ∉ GeneralCLIQUE := by
  intro h
  have hw := ((threeCNFToGeneralCliqueMap_mem_iff _).mp h).1
  simp [decodeCNF_encCNF, IsThreeCNF, tooWide] at hw

-- A stray end marker is skipped by the total decoder, yielding the empty CNF.
example : threeCNFToGeneralCliqueMap [.endMark] ∈ GeneralCLIQUE := by
  apply (threeCNFToGeneralCliqueMap_mem_iff _).mpr
  have he : decodeCNF [.endMark] = [] := by simp [decodeCNF]
  change IsThreeCNF _ ∧ CnfSatisfiable _
  rw [he]
  exact ⟨by simp [IsThreeCNF], ⟨fun _ => false, by simp [evalCNF]⟩⟩

end CLRS.Chapter34
