import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_35

/-! # Chapter 35 flagship trust surface -/

#check CLRS.ApproxVertexCover.Graph.approxVertexCover_two_approx
#check CLRS.TSP.TreeOn.tsp_two_approx
#check CLRS.ApproxSubsetSum.approxSubsetSum_fptas
#check CLRS.ApproxSubsetSum.approxSubsetSumWithCost_value
#check CLRS.ApproxSubsetSum.approxSubsetSumWithCost_work_le
#check CLRS.ApproxSubsetSum.approxSubsetSumWithCost_fptas

#assert_axioms CLRS.ApproxVertexCover.Graph.approxVertexCover_two_approx
#assert_axioms CLRS.TSP.TreeOn.tsp_two_approx
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSum_fptas
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSumWithCost_value
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSumWithCost_work_le
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSumWithCost_fptas

#assert_axioms CLRS.TSP.GraphAdapter.graphTour_two_approx
#assert_axioms CLRS.SetCover.greedySetCover_card_eq_cost
#assert_axioms CLRS.SetCover.greedySetCover_card_approx
#assert_axioms CLRS.SetCover.greedySetCover_card_ln_approx
#assert_axioms CLRS.RandomizedLP.VertexCoverLP.execute_correct

open CLRS.ApproxSubsetSum in
example {xs : List Nat} {t : Nat} {ε : Real} (hε : 0 < ε) (h1 : ε ≤ 1) (ht : 1 ≤ t) :
    let run := approxSubsetSumWithCost xs t ε
    run.value ∈ subsetSums xs ∧ run.value ≤ t ∧
      (optimalSum xs t : Real) ≤ (1 + ε) * (run.value : Real) ∧
      (run.work : Real) ≤ 48 * ((xs.length : Real) + 1) ^ 2 * (Real.log (t : Real) + 1) / ε :=
  CLRS.ApproxSubsetSum.approxSubsetSumWithCost_fptas hε h1 ht

-- §35.1 The vertex-cover problem
open CLRS.ApproxVertexCover in
example {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : CLRS.ApproxVertexCover.Graph V E) (E₀ : Finset E) (Cstar : Finset V) :
    G.IsVertexCoverOn E₀ Cstar →
      (∀ (e : E), G.src e ≠ G.dst e) → (G.approxVertexCover E₀).card ≤ 2 * Cstar.card :=
  CLRS.ApproxVertexCover.Graph.approxVertexCover_two_approx G E₀ Cstar

-- §35.2 The traveling-salesperson problem
open CLRS.TSP in
example {n : ℕ} (w : Graph (Fin n)) (r : Fin n) :
    (∀ (u v : Fin n), w u v = w v u) →
      (∀ (a b c : Fin n), w a c ≤ w a b + w b c) →
        (∀ (v : Fin n), w v v = 0) →
          ∀ {σ : Fin n → Fin n},
            Tour σ →
              tourCostTo w r (GraphAdapter.graphTour w r) ≤
                2 * TourCost w σ :=
  CLRS.TSP.GraphAdapter.graphTour_two_approx w r

-- §35.3 The set-covering problem
open CLRS.SetCover in
example {α : Type} [DecidableEq α] (X : Finset α) (F : Finset (Finset α))
    (hcov : ∀ x ∈ X, ∃ S ∈ F, x ∈ S) :
    ∀ C ⊆ F,
      Covers X C →
        ((greedySetCover F X hcov).card : ℚ) ≤
          ↑C.card * ↑(⌈Real.log ↑X.card⌉.toNat + 1) :=
  CLRS.SetCover.greedySetCover_card_ln_approx X F hcov

-- §35.4 Randomization and linear programming
open CLRS.RandomizedLP in
example {n m : ℕ} (G : CLRS.ApproxVertexCover.Graph (Fin n) (Fin m)) (edges : Finset (Fin m))
    (w : Fin n → ℚ) (hw : ∀ (v : Fin n), 0 ≤ w v) (C : Finset (Fin n)) :
    G.IsVertexCoverOn edges C →
      G.IsVertexCoverOn edges (VertexCoverLP.execute G edges w hw) ∧
        vertexWeight w
            (VertexCoverLP.execute G edges w hw) ≤
          2 * vertexWeight w C :=
  CLRS.RandomizedLP.VertexCoverLP.execute_correct G edges w hw C

#assert_axioms CLRS.RandomizedLP.max3cnf_approx
open CLRS.RandomizedLP in
example {n : ℕ} (F : Finset (Finset (Literal n))) :
    (∀ c ∈ F, Is3CNFClause c) →
      ∀ (σ₀ : Assignment n),
        7 / 8 * ↑(satisfiedCount F σ₀) ≤
          CLRS.Probability.fintypeExpect fun σ =>
            ∑ c ∈ F, CLRS.Probability.indicator (ClauseSatisfied c σ) :=
  CLRS.RandomizedLP.max3cnf_approx F

-- §35.3
example :
    ∀ {α : Type} [DecidableEq α] (X : Finset α) (F : Finset (Finset α)) (hcov : ∀ x ∈ X, ∃ S ∈ F, x ∈ S)
      (d : ℕ),
      (∀ S ∈ F, S.card ≤ d) →
        ∀ C ⊆ F, CLRS.SetCover.Covers X C → ↑(CLRS.SetCover.greedySetCover F X hcov).card ≤ harmonic d * ↑C.card :=
  CLRS.SetCover.greedySetCover_card_approx

-- §35.5
#assert_axioms CLRS.ApproxSubsetSum.approxListsWithCost_value
example :
    ∀ (δ : ℝ) (t : ℕ) (xs : List ℕ),
      (CLRS.ApproxSubsetSum.approxListsWithCost δ t xs).value = CLRS.ApproxSubsetSum.approxLists δ t xs :=
  CLRS.ApproxSubsetSum.approxListsWithCost_value

-- §35.4
#assert_axioms CLRS.RandomizedLP.Conditional.choose_approx
example :
    ∀ {n : ℕ} (F : CLRS.RandomizedLP.Conditional.Formula n),
      (∀ c ∈ F, CLRS.RandomizedLP.Is3CNFClause c) →
        7 * Finset.card F ≤ 8 * CLRS.RandomizedLP.satisfiedCount F (CLRS.RandomizedLP.Conditional.choose F) :=
  CLRS.RandomizedLP.Conditional.choose_approx
