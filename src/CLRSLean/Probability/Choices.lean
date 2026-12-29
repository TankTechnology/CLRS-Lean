import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card

/-!
# Finite uniform choices

A decision tree records each draw with its own number of options. A schedule
follows one path, {lit}`All` checks a property at every leaf, and {lit}`mean`
averages each node uniformly. Branches can have different depths and arities,
so the resulting distribution on leaves need not be uniform.
-/

namespace CLRS.Probability

/-- Each internal node requests a fresh draw among a positive number of options. -/
inductive Choices (α : Type) where
  | done (x : α)
  | pick (n : Nat) (hn : 0 < n) (next : Fin n → Choices α)

/-- A schedule chooses a legal offset given the number of earlier draws and the current arity. -/
abbrev Schedule := Nat → (n : Nat) → 0 < n → Fin n

namespace Choices

variable {α β : Type}

/-- Interpret the draws in execution order. -/
def run (s : Schedule) (k : Nat) : Choices α → α
  | .done x => x
  | .pick n hn next => run s (k + 1) (next (s k n hn))

/-- Continue an execution at each possible leaf, preserving earlier draws. -/
def bind (t : Choices α) (f : α → Choices β) : Choices β :=
  match t with
  | .done x => f x
  | .pick n hn next => .pick n hn fun i => (next i).bind f

/-- A postcondition on every possible result. -/
def All (t : Choices α) (p : α → Prop) : Prop :=
  match t with
  | .done x => p x
  | .pick _ _ next => ∀ i, (next i).All p

theorem All.run {t : Choices α} {p : α → Prop} (h : t.All p)
    (s : Schedule) (k : Nat) : p (t.run s k) := by
  induction t generalizing k with
  | done => exact h
  | pick n hn next ih => exact ih (s k n hn) (h _) (k + 1)

theorem All.bind {t : Choices α} {p : α → Prop} {f : α → Choices β} {q : β → Prop}
    (h : t.All p) (hf : ∀ x, p x → (f x).All q) : (t.bind f).All q := by
  induction t with
  | done x => exact hf x h
  | pick n hn next ih => exact fun i => ih i (h i)

/-- The uniform conditional law at each node gives each offset mass 1/n. -/
def mean (t : Choices α) (f : α → ℚ) : ℚ :=
  match t with
  | .done x => f x
  | .pick n _ next => (∑ i, (next i).mean f) / n

theorem mean_bind (t : Choices α) (f : α → Choices β) (g : β → ℚ) :
    (t.bind f).mean g = t.mean (fun x => (f x).mean g) := by
  induction t with
  | done => rfl
  | pick n hn next ih => simp only [bind, mean, ih]

theorem mean_const (t : Choices α) (c : ℚ) : t.mean (fun _ => c) = c := by
  induction t with
  | done => rfl
  | pick n hn next ih =>
    simp only [mean, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem mean_add_const (t : Choices α) (f : α → ℚ) (c : ℚ) :
    t.mean (fun x => c + f x) = c + t.mean f := by
  induction t with
  | done => rfl
  | pick n hn next ih =>
    simp only [mean, ih, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem All.mean_congr {t : Choices α} {p : α → Prop} {f g : α → ℚ}
    (h : t.All p) (heq : ∀ x, p x → f x = g x) : t.mean f = t.mean g := by
  induction t with
  | done x => exact heq x h
  | pick n hn next ih =>
    rw [mean, mean]
    exact congrArg (· / (n : ℚ)) (Finset.sum_congr rfl fun i _ => ih i (h i))

/-- A cost bound on every reachable result also holds in expectation. -/
theorem All.mean_le_mul {t : Choices α} {p : α → Prop} {f g : α → ℚ} {c : ℚ}
    (h : t.All p) (hle : ∀ x, p x → f x ≤ c * g x) :
    t.mean f ≤ c * t.mean g := by
  induction t with
  | done x => exact hle x h
  | pick n hn next ih =>
    rw [mean, mean, ← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih i (h i)) (Nat.cast_nonneg n)

end Choices
end CLRS.Probability
