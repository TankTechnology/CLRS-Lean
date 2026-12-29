import CLRSLean.FourthEdition.Chapter_35.Section_35_4_Randomization_And_Linear_Programming.Conditional
import CLRSLean.Audit.Axioms

open CLRS.RandomizedLP CLRS.RandomizedLP.Conditional
#assert_axioms CLRS.RandomizedLP.Conditional.choose_approx

private def opposite : Conditional.Formula 3 :=
  {{(0, true), (1, true), (2, true)}, {(0, false), (1, false), (2, false)}}

example : choose opposite 0 = false ∧ choose opposite 1 = true := by native_decide

example : 2 ≤ satisfiedCount opposite (choose opposite) := by
  have hf : ∀ c ∈ opposite, Is3CNFClause c := by
    simp [opposite, Is3CNFClause]
  have h := CLRS.RandomizedLP.Conditional.choose_approx opposite hf
  have : opposite.card = 2 := by decide
  omega

example : choose (∅ : Conditional.Formula 3) 2 = false := by native_decide
example : ¬ Is3CNFClause ({(0,true), (0,false), (2,true)} : Finset (Literal 3)) := by
  intro h
  exact h.2 (l₁ := (0,true)) (l₂ := (0,false)) (by decide) (by decide) (by decide) rfl
