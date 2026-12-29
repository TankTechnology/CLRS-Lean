import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_34

/-! # Chapter 34 flagship trust surface -/

#check CLRS.Chapter34.Turing.CookLevin.cookLevin_theorem
#check CLRS.Chapter34.CLIQUE_npComplete
#check CLRS.Chapter34.VERTEXCOVER_npComplete
#check CLRS.Chapter34.HAMCYCLE_npComplete
#check CLRS.Chapter34.TSP_npComplete
#check CLRS.Chapter34.SUBSETSUM_npComplete

#assert_axioms CLRS.Chapter34.Turing.CookLevin.cookLevin_theorem
#assert_axioms CLRS.Chapter34.CLIQUE_npComplete

/-- One audit declaration closes over every NP-completeness theorem exposed by
§34.5 without hiding
any of the four textbook reductions from the axiom audit. -/
private theorem section34_5_npComplete_bundle :
    CLRS.Chapter34.NPComplete CLRS.Chapter34.VERTEXCOVER ∧
      CLRS.Chapter34.NPComplete CLRS.Chapter34.HAMCYCLE ∧
      CLRS.Chapter34.NPComplete CLRS.Chapter34.TSP ∧
      CLRS.Chapter34.NPComplete CLRS.Chapter34.SUBSETSUM :=
  ⟨CLRS.Chapter34.VERTEXCOVER_npComplete,
    CLRS.Chapter34.HAMCYCLE_npComplete,
    CLRS.Chapter34.TSP_npComplete,
    CLRS.Chapter34.SUBSETSUM_npComplete⟩

#assert_axioms section34_5_npComplete_bundle

#assert_axioms CLRS.Chapter34.cliqueToVertexCoverMap_mem_VERTEXCOVER_iff

example (input : List CLRS.Chapter34.CliqueSym) :
    CLRS.Chapter34.cliqueToVertexCoverMap input ∈ CLRS.Chapter34.VERTEXCOVER ↔
      input ∈ CLRS.Chapter34.GeneralCLIQUE :=
  CLRS.Chapter34.cliqueToVertexCoverMap_mem_VERTEXCOVER_iff input

#assert_axioms CLRS.Chapter34.threeCNFToGeneralCliqueMap_mem_iff

-- §34.1 Polynomial time
#assert_axioms CLRS.Chapter34.ClassP_union
open CLRS.Chapter34 in
example {Γ : Type} [Inhabited Γ] (L₁ L₂ : CLRS.Chapter34.Language Γ) :
    L₁ ∈ ClassP Γ →
      L₂ ∈ ClassP Γ → L₁ ∪ L₂ ∈ ClassP Γ :=
  CLRS.Chapter34.ClassP_union L₁ L₂

-- §34.2 Polynomial-time verification
#assert_axioms CLRS.Chapter34.ClassP_subset_ClassNP
open CLRS.Chapter34 in
example {Γ : Type} [Inhabited Γ] :
    ClassP Γ ⊆ ClassNP Γ :=
  CLRS.Chapter34.ClassP_subset_ClassNP

-- §34.3 NP-completeness and reducibility
#assert_axioms CLRS.Chapter34.PolyTimeReducible.trans
open CLRS.Chapter34 in
example {Γ₁ Γ₂ Γ₃ : Type} {L₁ : CLRS.Chapter34.Language Γ₁} {L₂ : CLRS.Chapter34.Language Γ₂}
    {L₃ : CLRS.Chapter34.Language Γ₃} :
    PolyTimeReducible L₁ L₂ →
      PolyTimeReducible L₂ L₃ → PolyTimeReducible L₁ L₃ :=
  CLRS.Chapter34.PolyTimeReducible.trans

-- §34.4 NP-completeness proofs
open CLRS.Chapter34 in
example :
    NPComplete CLIQUE :=
  CLRS.Chapter34.CLIQUE_npComplete

open CLRS.Chapter34 in
example (input : List CNFSym) :
    threeCNFToGeneralCliqueMap input ∈ GeneralCLIQUE ↔
      input ∈ ThreeCNFSat :=
  CLRS.Chapter34.threeCNFToGeneralCliqueMap_mem_iff input

-- §34.4
#assert_axioms CLRS.Chapter34.Turing.CookLevin.cookLevinMap_mem_generalCircuitSAT_iff
example :
    ∀ {Γ : Type} {L : CLRS.Chapter34.Language Γ} (W : CLRS.Chapter34.Turing.CookLevin.VerifierWitness L)
      (x : List Γ), CLRS.Chapter34.Turing.CookLevin.cookLevinMap W x ∈ CLRS.Chapter34.GeneralCircuitSAT ↔ x ∈ L :=
  CLRS.Chapter34.Turing.CookLevin.cookLevinMap_mem_generalCircuitSAT_iff

-- §34.4
#assert_axioms CLRS.Chapter34.Turing.CookLevin.cookLevinMap_polyTimeComputable
example :
    ∀ {Γ : Type} {L : CLRS.Chapter34.Language Γ} (W : CLRS.Chapter34.Turing.CookLevin.VerifierWitness L),
      CLRS.Chapter34.PolyTimeComputable id id (CLRS.Chapter34.Turing.CookLevin.cookLevinMap W) :=
  CLRS.Chapter34.Turing.CookLevin.cookLevinMap_polyTimeComputable

-- §34.5
#assert_axioms CLRS.Chapter34.SubsetSumReduction.cnfToSubsetSum_correct
example :
    ∀ {formula : CLRS.Chapter34.CNF},
      CLRS.Chapter34.IsThreeCNF formula →
        (CLRS.Chapter34.CnfSatisfiable formula ↔
          (CLRS.Chapter34.SubsetSumReduction.cnfToSubsetSum formula).HasSubsetSum) :=
  CLRS.Chapter34.SubsetSumReduction.cnfToSubsetSum_correct

-- §34.5
#assert_axioms CLRS.Chapter34.TSPReduction.hamiltonianToTSP_correct
example :
    ∀ (G : CLRS.Chapter34.HamiltonianCycleInstance),
      CLRS.Chapter34.CliqueInstance.HasHamiltonianCycle G ↔
        (CLRS.Chapter34.TSPReduction.hamiltonianToTSP G).HasTour :=
  CLRS.Chapter34.TSPReduction.hamiltonianToTSP_correct

-- §34.4
#assert_axioms CLRS.Chapter34.Turing.CookLevin.circuit_budget
example :
    ∀ {Γ : Type} {L : CLRS.Chapter34.Language Γ} (W : CLRS.Chapter34.Turing.CookLevin.VerifierWitness L)
      (x : List Γ),
      have machine := CLRS.Chapter34.Turing.CookLevin.cookLevinMap_computableInPolyTime W;
      have y :=
        CLRS.Chapter34.Turing.PolyBuilder.fixedPairDecode CLRS.Chapter34.Turing.CookLevin.circuitSymPairDecode
          (CLRS.Chapter34.Turing.CookLevin.packed W x);
      y = CLRS.Chapter34.Turing.CookLevin.cookLevinMap W x ∧
        (y ∈ CLRS.Chapter34.GeneralCircuitSAT ↔ x ∈ L) ∧
          (machine.outputsFun x).steps + (CLRS.Chapter34.Turing.CookLevin.packed W x).length + y.length +
              CLRS.Chapter34.Turing.PolyBuilder.fixedPairDecodeSteps
                (CLRS.Chapter34.Turing.CookLevin.packed W x) ≤
            Polynomial.eval x.length (CLRS.Chapter34.Turing.CookLevin.compilerBudget W) :=
  CLRS.Chapter34.Turing.CookLevin.circuit_budget
