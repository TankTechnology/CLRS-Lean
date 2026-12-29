import CLRSLean.FourthEdition.Chapter_35.Section_35_4_Randomization_And_Linear_Programming

/-!
# Conditional expectations for MAX-3-CNF

At a free variable the contribution to the falsification probability is one
half. A fixed literal contributes zero or one. Doubling these three factors
makes the expected number of unsatisfied clauses an integer in units of 1/8.
The algorithm evaluates both extensions and commits to the smaller penalty,
breaking ties toward false. It never enumerates all assignments.
-/

namespace CLRS.RandomizedLP.Conditional
open Finset
variable {n : ℕ}

abbrev Partial (n : ℕ) := Fin n → Option Bool
abbrev Formula (n : ℕ) := Finset (Finset (Literal n))

def weight (a : Partial n) (l : Literal n) : ℕ :=
  match a l.1 with
  | none => 1
  | some b => if b = l.2 then 0 else 2

def penalty (F : Formula n) (a : Partial n) : ℕ :=
  ∑ c ∈ F, ∏ l ∈ c, weight a l

def fixBit (a : Partial n) (i : Fin n) (b : Bool) : Partial n :=
  Function.update a i (some b)

def step (F : Formula n) (a : Partial n) (i : Fin n) : Partial n :=
  let x := fixBit a i false
  let y := fixBit a i true
  if penalty F x ≤ penalty F y then x else y

private theorem split_clause (c : Finset (Literal n)) (hc : Is3CNFClause c)
    (a : Partial n) (i : Fin n) (hi : a i = none) :
    (∏ l ∈ c, weight (fixBit a i false) l) + (∏ l ∈ c, weight (fixBit a i true) l) =
      2 * ∏ l ∈ c, weight a l := by
  have stable (s : Finset (Literal n)) (hs : ∀ l ∈ s, l.1 ≠ i) (b : Bool) :
      (∏ l ∈ s, weight (fixBit a i b) l) = ∏ l ∈ s, weight a l := by
    apply prod_congr rfl
    intro l hl
    simp [weight, fixBit, hs l hl]
  by_cases h : ∃ l ∈ c, l.1 = i
  · obtain ⟨l, hl, rfl⟩ := h
    have rest : ∀ x ∈ c.erase l, x.1 ≠ l.1 := by
      intro x hx
      exact hc.2 (mem_erase.mp hx).2 hl (mem_erase.mp hx).1
    rw [← mul_prod_erase c _ hl, ← mul_prod_erase c (weight (fixBit a l.1 true)) hl,
        ← mul_prod_erase c (weight a) hl, stable _ rest, stable _ rest]
    cases hbit : l.2 <;> simp [weight, fixBit, hi, hbit]
  · push Not at h
    rw [stable _ h, stable _ h, two_mul]

/-- Exact conservation of the two child penalties. -/
theorem penalty_split (F : Formula n) (hf : ∀ c ∈ F, Is3CNFClause c)
    (a : Partial n) (i : Fin n) (hi : a i = none) :
    penalty F (fixBit a i false) + penalty F (fixBit a i true) = 2 * penalty F a := by
  unfold penalty
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun c hc => split_clause c (hf c hc) a i hi

theorem step_le (F : Formula n) (hf : ∀ c ∈ F, Is3CNFClause c)
    (a : Partial n) (i : Fin n) (hi : a i = none) :
    penalty F (step F a i) ≤ penalty F a := by
  have h := penalty_split F hf a i hi
  unfold step
  dsimp only
  split <;> omega

private theorem run_spec (F : Formula n) (hf : ∀ c ∈ F, Is3CNFClause c)
    (xs : List (Fin n)) (hd : xs.Nodup) (a : Partial n)
    (h : ∀ i, a i = none ↔ i ∈ xs) :
    penalty F (xs.foldl (step F) a) ≤ penalty F a ∧
    ∀ i, (xs.foldl (step F) a) i ≠ none := by
  induction xs generalizing a with
  | nil => simp_all
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    have next : ∀ i, step F a x i = none ↔ i ∈ xs := by
      intro i
      by_cases he : i = x
      · subst i
        unfold step
        split <;> simp [fixBit, hx]
      · unfold step
        split <;> simp [fixBit, he, h]
    obtain ⟨hle, he⟩ := ih hd _ next
    exact ⟨hle.trans (step_le F hf a x ((h x).mpr (by simp))), he⟩

def choose (F : Formula n) : Assignment n :=
  let a := (List.finRange n).foldl (step F) (fun _ => none)
  fun i => (a i).getD false

private theorem full_penalty (F : Formula n) (hf : ∀ c ∈ F, Is3CNFClause c)
    (σ : Assignment n) :
    penalty F (fun i => some (σ i)) + 8 * satisfiedCount F σ = 8 * F.card := by
  have per (c : Finset (Literal n)) (hc : c ∈ F) :
      (∏ l ∈ c, weight (fun i => some (σ i)) l) =
      if ¬ ClauseSatisfied c σ then 8 else 0 := by
    split
    next h =>
      have eq : ∀ l ∈ c, weight (fun i => some (σ i)) l = 2 := by
        intro l hl
        have hn : σ l.1 ≠ l.2 := fun e => h ⟨l, hl, e⟩
        simp [weight, hn]
      rw [prod_congr rfl eq, prod_const, (hf c hc).1]
      rfl
    next h =>
      obtain ⟨l, hl, he⟩ := not_not.mp h
      exact prod_eq_zero hl (by simp [weight, show σ l.1 = l.2 from he])
  unfold penalty satisfiedCount
  rw [sum_congr rfl per, ← sum_filter, sum_const, smul_eq_mul]
  have hh := card_filter_add_card_filter_not (s := F) (fun c => ClauseSatisfied c σ)
  omega

/-- A deterministic assignment satisfying at least seven eighths of the clauses. -/
theorem choose_approx (F : Formula n) (hf : ∀ c ∈ F, Is3CNFClause c) :
    7 * F.card ≤ 8 * satisfiedCount F (choose F) := by
  let a := (List.finRange n).foldl (step F) (fun _ => none)
  have ha : penalty F a ≤ penalty F (fun _ => none) ∧ ∀ i, a i ≠ none :=
    run_spec F hf _ (List.nodup_finRange n) _ (by simp)
  have init : penalty F (fun _ => none) = F.card := by simp [penalty, weight]
  have he : (fun i => some (choose F i)) = a := by
    funext i
    change some ((a i).getD false) = a i
    cases h : a i with
    | none => exact (ha.2 i h).elim
    | some b => rfl
  have last := full_penalty F hf (choose F)
  rw [he] at last
  omega

end CLRS.RandomizedLP.Conditional
