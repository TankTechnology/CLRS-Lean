import CLRSLean.Probability.Choices
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Completed random executions

A trace records exactly the offsets consumed on a path. Dependent pairs allow
each branch to use its own number of later draws. Two traces ending at equal
values still contribute separately to the expectation.
-/
namespace CLRS.Probability.Choices

variable {α : Type}

/-- There is one empty trace at a leaf. -/
def Trace : Choices α → Type
  | .done _ => Unit
  | .pick n _ next => (i : Fin n) × Trace (next i)

instance traceFintype : (t : Choices α) → Fintype t.Trace
  | .done _ => inferInstanceAs (Fintype Unit)
  | .pick n _ next =>
    letI : ∀ i, Fintype (next i).Trace := fun i => traceFintype (next i)
    inferInstanceAs (Fintype ((i : Fin n) × Trace (next i)))

def weight : (t : Choices α) → t.Trace → ℚ
  | .done _, _ => 1
  | .pick n _ next, p => weight (next p.1) p.2 / n

def outcome : (t : Choices α) → t.Trace → α
  | .done x, _ => x
  | .pick _ _ next, p => outcome (next p.1) p.2

theorem weight_pos (t : Choices α) (p : t.Trace) : 0 < t.weight p := by
  induction t with
  | done => exact one_pos
  | pick n hn next ih =>
    exact div_pos (ih p.1 p.2) (Nat.cast_pos.mpr hn)

/-- Read the precise path consumed by a schedule starting at draw k. -/
def record (s : Schedule) (k : Nat) : (t : Choices α) → t.Trace
  | .done _ => ()
  | .pick n hn next => ⟨s k n hn, record s (k + 1) (next (s k n hn))⟩

theorem outcome_record (t : Choices α) (s : Schedule) (k : Nat) :
    t.outcome (t.record s k) = t.run s k := by
  induction t generalizing k with
  | done => rfl
  | pick n hn next ih => exact ih (s k n hn) (k + 1)

/-- Every completed trace can be replayed by a legal schedule. -/
theorem replay (t : Choices α) (p : t.Trace) (k : Nat) :
    ∃ s : Schedule, t.record s k = p ∧ t.run s k = t.outcome p := by
  suffices ∃ s : Schedule, t.record s k = p by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs, by rw [← hs, outcome_record]⟩
  induction t generalizing k with
  | done x => exact ⟨fun _ _ h => ⟨0, h⟩, Subsingleton.elim (α := Unit) _ _⟩
  | pick n hn next ih =>
    obtain ⟨i, rest⟩ := p
    obtain ⟨s, hs⟩ := ih i rest (k + 1)
    let s' : Schedule := fun j m hm =>
      if j = k then ⟨i.val % m, Nat.mod_lt _ hm⟩ else s j m hm
    have agree (u : Choices α) (j : Nat) (hj : k < j) :
        u.record s' j = u.record s j := by
      induction u generalizing j with
      | done => rfl
      | pick m hm f recHyp =>
        have eq : s' j m hm = s j m hm := if_neg hj.ne'
        rw [record, record, eq, recHyp _ (j+1) (Nat.lt_succ_of_lt hj)]
    have atRoot : s' k n hn = i := by
      simp [s', Nat.mod_eq_of_lt i.isLt]
    exact ⟨s', by rw [record, atRoot, agree _ (k+1) (Nat.lt_succ_self k), hs]⟩

/-- Integrate a statistic over the finite paths of a run. -/
def expectation (t : Choices α) (f : α → ℚ) : ℚ :=
  ∑ p : t.Trace, t.weight p * f (t.outcome p)

theorem expectation_eq_mean (t : Choices α) (f : α → ℚ) :
    t.expectation f = t.mean f := by
  induction t with
  | done x =>
    change (∑ _ : Unit, (1 : ℚ) * f x) = f x
    simp
  | pick n hn next ih =>
    change (∑ p : (i : Fin n) × Trace (next i),
      (next p.1).weight p.2 / n * f ((next p.1).outcome p.2)) =
      (∑ i, (next i).mean f) / n
    rw [Fintype.sum_sigma, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ih, expectation, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => div_mul_eq_mul_div _ _ _

theorem weight_sum (t : Choices α) : (∑ p : t.Trace, t.weight p) = 1 := by
  simpa [expectation] using (t.expectation_eq_mean (fun _ => 1)).trans (t.mean_const 1)

end CLRS.Probability.Choices
