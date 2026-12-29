import CLRSLean.FourthEdition.Chapter_34

open CLRS.Chapter34 CLRS.Chapter34.Turing.CookLevin

-- The two obligations have to refer to exactly the same word map.
example {Γ : Type} {L : CLRS.Chapter34.Language Γ} (W : VerifierWitness L) :
    PolyTimeReducible L GeneralCircuitSAT :=
  ⟨cookLevinMap W, CLRS.Chapter34.Turing.CookLevin.cookLevinMap_polyTimeComputable W,
    fun x => (CLRS.Chapter34.Turing.CookLevin.cookLevinMap_mem_generalCircuitSAT_iff W x).symm⟩

example {Γ : Type} {L : CLRS.Chapter34.Language Γ} (W : VerifierWitness L) (a : Γ) (xs : List Γ)
    (he : [] ∉ L) (hm : a :: xs ∈ L) :
    cookLevinMap W [] ∉ GeneralCircuitSAT ∧ cookLevinMap W (a :: xs) ∈ GeneralCircuitSAT :=
  ⟨fun h => he ((cookLevinMap_mem_generalCircuitSAT_iff W []).mp h),
    (cookLevinMap_mem_generalCircuitSAT_iff W _).mpr hm⟩

open CLRS.Chapter34.SubsetSumReduction

example : (cnfToSubsetSum [[.pos 0]]).HasSubsetSum := by
  apply (CLRS.Chapter34.SubsetSumReduction.cnfToSubsetSum_correct
    (formula := [[.pos 0]]) (by simp [IsThreeCNF])).mp
  exact ⟨fun _ => true, by simp [evalCNF, evalClause, evalLit]⟩

example : ¬ (cnfToSubsetSum [[.pos 0], [.neg 0]]).HasSubsetSum := by
  intro h
  obtain ⟨σ, hs⟩ := (cnfToSubsetSum_correct (formula := [[.pos 0], [.neg 0]])
    (by simp [IsThreeCNF])).mpr h
  simp [evalCNF, evalClause, evalLit] at hs

example : ¬ IsThreeCNF [[.pos 0, .pos 1, .pos 2, .neg 3]] := by simp [IsThreeCNF]

open CLRS.Chapter34.TSPReduction
private def triangle : HamiltonianCycleInstance := ⟨3, 3, [(0,1), (1,2), (0,2)]⟩
private def isolated : HamiltonianCycleInstance := ⟨3, 3, []⟩

example : (hamiltonianToTSP triangle).HasTour :=
  (CLRS.Chapter34.TSPReduction.hamiltonianToTSP_correct triangle).mp ⟨[0,1,2], by decide⟩

example : ¬ (hamiltonianToTSP isolated).HasTour := by
  intro h
  obtain ⟨path, _, _, hlen, _, adj⟩ := (hamiltonianToTSP_correct isolated).mpr h
  match path with
  | [] => contradiction
  | [_] => simp [isolated] at hlen
  | x :: y :: tail =>
    have ha := adj.1.1
    simp [CliqueInstance.Adj, isolated] at ha
