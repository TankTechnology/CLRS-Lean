import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_24

/-! # Chapter 24 flagship trust surface -/

#check CLRS.Chapter26.edmondsKarp_maximal
#check CLRS.Chapter26.augmentation_count_bound
#check CLRS.Chapter26.Flow.maximal_iff_exists_cut_value_eq

#assert_axioms CLRS.Chapter26.edmondsKarp_maximal
#assert_axioms CLRS.Chapter26.augmentation_count_bound
#assert_axioms CLRS.Chapter26.Flow.maximal_iff_exists_cut_value_eq

example :
    let G : CLRS.Chapter26.FlowNetwork Bool :=
      { c := fun _ _ => 0
        s := false
        t := true
        hc_nonneg := by simp
        hc_self := by simp
        hs_ne_t := by decide }
    let φ : CLRS.Chapter26.Flow Bool G :=
      { f := fun _ _ => 0
        hcapacity := by simp [G]
        hskew_symm := by simp
        hconservation := by simp }
    φ.value = 0 := by
  simp [CLRS.Chapter26.Flow.value]

#assert_axioms CLRS.Chapter26.SparseEK.execute_maximal
#assert_axioms CLRS.Chapter26.SparseEK.execute_augmentations_le
#assert_axioms CLRS.Chapter26.SparseEK.execute_work_bound
#assert_axioms CLRS.Chapter26.SparseEK.execute_work_empty

#assert_axioms CLRS.Chapter26.RelabelExecution.initial_valid
#assert_axioms CLRS.Chapter26.RelabelExecution.Trace.toRelabelToFrontRun
#assert_axioms CLRS.Chapter26.RelabelExecution.execute_terminal
#assert_axioms CLRS.Chapter26.RelabelExecution.initialized_maximum_flow
#assert_axioms CLRS.Chapter26.RelabelExecution.initialized_work_le_cubic
#assert_axioms CLRS.Chapter26.RelabelExecution.initialized_correct_and_cost
#assert_axioms CLRS.Chapter26.SparseEK.execute_work_uniform

#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_refines
#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_maximal
#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_searches
#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_augmentations_le
#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_cut
#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_minimum
#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_work_bound
#assert_axioms CLRS.Chapter26.SparseEK.executeEarly_work_empty

open CLRS.Chapter26 CLRS.Chapter26.SparseEK

example {V : Type*} [Fintype V] [DecidableEq V] {G : FlowNetwork V}
    (input : CapacityInput G) :
    let r := executeEarly input
    G.s ∈ r.cut ∧ G.t ∉ r.cut ∧ r.flow.value = ∑ u ∈ r.cut, ∑ v ∈ r.cutᶜ, G.c u v :=
  CLRS.Chapter26.SparseEK.executeEarly_cut input

example {V : Type*} [Fintype V] [DecidableEq V] {G : FlowNetwork V}
    (input : CapacityInput G) :
    (executeEarly input).searches = (executeEarly input).augmentations + 1 :=
  CLRS.Chapter26.SparseEK.executeEarly_searches input

example {V : Type*} [Fintype V] [DecidableEq V] {G : FlowNetwork V}
    (input : CapacityInput G) :
    let r := executeEarly input
    r.exhausted = false ∧ r.searches = r.augmentations + 1 ∧
      r.flow = (execute input).flow ∧ r.work ≤ (execute input).work ∧
      r.augmentations = (execute input).augmentations ∧
      r.cut = (residualBFS r.flow).visited :=
  CLRS.Chapter26.SparseEK.executeEarly_refines input

universe u

-- §24.1 Flow networks
#assert_axioms CLRS.Chapter26.Flow.value_le_cut_capacity
open CLRS.Chapter26 in
example {V : Type u} [Fintype V] [DecidableEq V]
    {G : FlowNetwork V} (φ ψ : Flow V G) (S : Finset V) :
    G.s ∈ S → G.t ∉ S → ψ.value ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v :=
  CLRS.Chapter26.Flow.value_le_cut_capacity φ ψ S

-- §24.3 Maximum bipartite matching
#assert_axioms CLRS.Chapter26.matchingOfIntegralFlow_size
open CLRS.Chapter26 in
example {V : Type u} [Fintype V] [DecidableEq V]
    {G : BipartiteGraph V}
    (φ : Flow (V ⊕ Bool) (toFlowNetwork V G))
    (hint : φ.IsIntegral) :
    ↑(matchingOfIntegralFlow φ hint).size = φ.value :=
  CLRS.Chapter26.matchingOfIntegralFlow_size φ hint

-- §24.4 Push-relabel algorithms
#assert_axioms CLRS.Chapter26.maximal_of_no_overflow
open CLRS.Chapter26 in
example {V : Type u} [Fintype V] [DecidableEq V]
    {G : FlowNetwork V} (φ : Preflow V G) (h : V → ℕ) :
    IsValidHeight φ h →
      ∀ (hnoflow : ∀ (u : V), u ≠ G.s → u ≠ G.t → φ.excess u = 0), (φ.toFlow hnoflow).isMaximal :=
  CLRS.Chapter26.maximal_of_no_overflow φ h

#assert_axioms CLRS.Chapter26.pushBy_validHeight
open CLRS.Chapter26 in
example {V : Type u} [Fintype V] [DecidableEq V]
    {G : FlowNetwork V} (φ : Preflow V G) (h : V → ℕ) :
    IsValidHeight φ h →
      ∀ (u v : V) (huv : u ≠ v) (δ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_le_excess : δ ≤ φ.excess u)
        (hδ_le_residual : δ ≤ φ.residualCapacity u v),
        h u = h v + 1 →
          IsValidHeight
            (pushBy φ u v huv δ hδ_nonneg hδ_le_excess hδ_le_residual) h :=
  CLRS.Chapter26.pushBy_validHeight φ h

#assert_axioms CLRS.Chapter26.relabel_validHeight
open CLRS.Chapter26 in
example {V : Type u} [Fintype V] [DecidableEq V]
    {G : FlowNetwork V} (φ : Preflow V G) (h : V → ℕ) :
    IsValidHeight φ h →
      ∀ (u : V),
        u ≠ G.s →
          u ≠ G.t →
            ∀ (hres : ∃ v, φ.residualEdge u v),
              (∀ (v : V), φ.residualEdge u v → h u ≤ h v) →
                IsValidHeight φ (relabel φ h u hres) :=
  CLRS.Chapter26.relabel_validHeight φ h

-- §24.5 Relabel-to-front
open CLRS.Chapter26 in
example {V : Type u} [Fintype V] [DecidableEq V]
    (G : FlowNetwork V) :
    (RelabelExecution.initializedFlow G).isMaximal ∧
      RelabelExecution.initializedWork G ≤
        864 * Fintype.card V * Fintype.card V * Fintype.card V :=
  CLRS.Chapter26.RelabelExecution.initialized_correct_and_cost G

universe depthU1

-- §24.2
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      (input : CLRS.Chapter26.SparseEK.CapacityInput G),
      0 < (CLRS.Chapter26.SparseEK.positiveArcs G).card →
        (CLRS.Chapter26.SparseEK.executeEarly input).work ≤
          130 * Fintype.card V * (CLRS.Chapter26.SparseEK.positiveArcs G).card ^ 2 :=
  CLRS.Chapter26.SparseEK.executeEarly_work_bound

-- §24.2
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      (φ : CLRS.Chapter26.Flow V G), φ.isMaximal ↔ ∃ S, G.s ∈ S ∧ G.t ∉ S ∧ φ.value = ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v :=
  CLRS.Chapter26.Flow.maximal_iff_exists_cut_value_eq

-- §24.2
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      (input : CLRS.Chapter26.SparseEK.CapacityInput G),
      0 < (CLRS.Chapter26.SparseEK.positiveArcs G).card →
        (CLRS.Chapter26.SparseEK.execute input).work ≤
          130 * Fintype.card V * (CLRS.Chapter26.SparseEK.positiveArcs G).card ^ 2 :=
  CLRS.Chapter26.SparseEK.execute_work_bound

-- §24.4
#assert_axioms CLRS.Chapter26.height_le_of_overflowing
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      (φ : CLRS.Chapter26.Preflow V G) (h : V → ℕ),
      CLRS.Chapter26.IsValidHeight φ h → ∀ (u : V), u ≠ G.s → 0 < φ.excess u → h u ≤ 2 * Fintype.card V - 1 :=
  CLRS.Chapter26.height_le_of_overflowing

-- §24.2
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.executeIndexed_value
example :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      (input : CLRS.Chapter26.SparseEK.CapacityInput G) (policy : CLRS.Chapter26.SparseEK.Indexed.Policy G)
      (reference : CLRS.Chapter26.SparseEK.CapacityInput G),
      (CLRS.Chapter26.SparseEK.Indexed.State.flow input
            (CLRS.Chapter26.SparseEK.Indexed.executeIndexed input policy)).value =
        (CLRS.Chapter26.SparseEK.executeEarly reference).flow.value :=
  CLRS.Chapter26.SparseEK.Indexed.executeIndexed_value

-- §24.2
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.executeIndexed_cut
example :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      (input : CLRS.Chapter26.SparseEK.CapacityInput G) (policy : CLRS.Chapter26.SparseEK.Indexed.Policy G),
      have S := CLRS.Chapter26.SparseEK.Indexed.cut input policy;
      G.s ∈ S ∧
        G.t ∉ S ∧
          (CLRS.Chapter26.SparseEK.Indexed.State.flow input
                (CLRS.Chapter26.SparseEK.Indexed.executeIndexed input policy)).value =
            ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v :=
  CLRS.Chapter26.SparseEK.Indexed.executeIndexed_cut

-- §24.2
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.executeIndexed_writes
example :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      (input : CLRS.Chapter26.SparseEK.CapacityInput G) (policy : CLRS.Chapter26.SparseEK.Indexed.Policy G),
      (CLRS.Chapter26.SparseEK.Indexed.executeIndexed input policy).writes ≤
        ((CLRS.Chapter26.SparseEK.support G).card * Fintype.card V + 1) *
          (2 * (CLRS.Chapter26.SparseEK.support G).card) :=
  CLRS.Chapter26.SparseEK.Indexed.executeIndexed_writes
