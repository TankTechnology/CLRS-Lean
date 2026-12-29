import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_29

/-! # Chapter 29 flagship trust surface -/

#check CLRS.Chapter29.GeneralLP.solve_complete
#check CLRS.Chapter29.StandardLP.strongDuality
#check CLRS.Chapter29.StandardLP.complementarySlackness_iff_optimal

#assert_axioms CLRS.Chapter29.GeneralLP.solve_complete
#assert_axioms CLRS.Chapter29.StandardLP.strongDuality
#assert_axioms CLRS.Chapter29.StandardLP.complementarySlackness_iff_optimal

example {m n : ℕ} (P : CLRS.Chapter29.StandardLP m n) (x : Fin n → ℝ) :
    P.objective x = P.c ⬝ᵥ x := by
  rfl

example {m n : ℕ} (P : CLRS.Chapter29.StandardLP m n)
    {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : P.IsFeasible x) (hy : P.IsDualFeasible y) :
    P.ComplementarySlackness x y ↔ P.IsOptimal x ∧ P.IsDualOptimal y :=
  CLRS.Chapter29.StandardLP.complementarySlackness_iff_optimal P hx hy

#assert_axioms CLRS.Chapter29.StandardLP.existsUnique_slackExtension_iff

universe u

-- §29.1 Linear programming formulations and algorithms
open CLRS.Chapter29 in
example {m n : ℕ} (P : StandardLP m n) {x : Fin n → ℝ} :
    P.IsFeasible x ↔ ∃! s, P.IsSlackExtension x s :=
  CLRS.Chapter29.StandardLP.existsUnique_slackExtension_iff P

-- §29.2 Formulating problems as linear programs
#assert_axioms CLRS.Chapter29.ShortestPathLP.optimal_of_attained_walk
open CLRS.Chapter29 in
example {V : Type u} [Fintype V] [DecidableEq V]
    {G : CLRS.Chapter24.WeightedGraph V} {s t : V} {d : V → ℝ} :
    ShortestPathLP.IsFeasible G s d →
      ∀ (p : List V),
        G.IsWalkFrom s t p →
          CLRS.Chapter24.WeightedGraph.walkWeight G.w p = d t →
            ShortestPathLP.IsOptimal G s t d :=
  CLRS.Chapter29.ShortestPathLP.optimal_of_attained_walk

-- §29.1
example :
    ∀ (G : CLRS.Chapter29.GeneralLP), (¬∃ x, G.IsFeasible x) ∨ (∃ x, G.IsOptimal x) ∨ G.IsUnbounded :=
  CLRS.Chapter29.GeneralLP.solve_complete

-- §29.3
#assert_axioms CLRS.Chapter29.Dictionary.dualCertificate_isDualFeasible
example :
    ∀ {m n : ℕ} (P : CLRS.Chapter29.StandardLP m n) (D : CLRS.Chapter29.Dictionary m n),
      P.initialDictionary.Equivalent D → (∀ (j : Fin n), D.c j ≤ 0) → P.IsDualFeasible D.dualCertificate :=
  CLRS.Chapter29.Dictionary.dualCertificate_isDualFeasible

-- §29.3
example :
    ∀ {m n : ℕ} (P : CLRS.Chapter29.StandardLP m n),
      (∃ x, P.IsFeasible x) →
        ¬P.IsUnbounded → ∃ x y, P.IsOptimal x ∧ P.IsDualOptimal y ∧ P.objective x = P.dualObjective y :=
  CLRS.Chapter29.StandardLP.strongDuality

-- §29.3
#assert_axioms CLRS.Chapter29.StandardLP.weak_duality
example :
    ∀ {m n : ℕ} (P : CLRS.Chapter29.StandardLP m n) {x : Fin n → ℝ} {y : Fin m → ℝ},
      P.IsFeasible x → P.IsDualFeasible y → P.objective x ≤ P.dualObjective y :=
  CLRS.Chapter29.StandardLP.weak_duality

-- §29.2
#assert_axioms CLRS.Chapter29.MaximumFlowLP.optimal_iff_cut
example :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.FlowNetwork V}
      {f : V → V → ℝ},
      CLRS.Chapter29.MaximumFlowLP.IsFeasible (CLRS.Chapter29.MaximumFlowLP.network G) f →
        (CLRS.Chapter29.MaximumFlowLP.IsOptimal (CLRS.Chapter29.MaximumFlowLP.network G) f ↔
          ∃ S,
            G.s ∈ S ∧
              G.t ∉ S ∧
                CLRS.Chapter29.MaximumFlowLP.objective (CLRS.Chapter29.MaximumFlowLP.network G) f =
                  ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v) :=
  CLRS.Chapter29.MaximumFlowLP.optimal_iff_cut
