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
