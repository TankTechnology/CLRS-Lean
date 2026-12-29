import CLRSLean.FourthEdition.Chapter_27

section Rental
open CLRS.SkiRental

example : rentThenBuyCost 2 6 2 2 ≤ 2 * optCost 2 6 2 ∧
    rentThenBuyCost 2 6 2 3 ≤ 2 * optCost 2 6 3 ∧ ¬ ((3 : ℝ) * 2 < 6) := by
  have h := CLRS.SkiRental.rentThenBuy_two_competitive 2 6 (a := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h 2, h 3, by norm_num⟩

example : rentThenBuyCost 2 6 2 2 = 4 ∧ rentThenBuyCost 2 6 2 3 = 10 := by
  norm_num [rentThenBuyCost]

private def adversary (s : Strategy) : Prop :=
  ∃ T, 0 < T ∧ 0 < optCost 2 6 T ∧ 5/3 * optCost 2 6 T ≤ onlineCost 2 6 s T

example : adversary none ∧ adversary (some 2) := by
  have h (s : Strategy) : adversary s := by
    unfold adversary
    rw [show (5 : ℝ)/3 = 2 - 2/6 by norm_num]
    exact CLRS.SkiRental.skiRental_lower_bound 2 6 (by norm_num) (by norm_num) s
  exact ⟨h _, h _⟩

example : onlineCost 2 6 none 5 = 5/3 * optCost 2 6 5 ∧
    onlineCost 2 6 (some 2) 3 = 5/3 * optCost 2 6 3 := by
  norm_num [onlineCost, rentThenBuyCost, optCost, min_def]
end Rental

section Cache
open CLRS.OnlineCaching

private def flushing : Algorithm (Fin 3) 2 := flushAlgorithm (by decide)
private def requests : List (Fin 3) := [0,1,0,2,2]

example : lruMissesGo 2 [] requests = 3 ∧ missesGo flushing ∅ requests = 4 ∧
    lruMissesGo 2 [] requests ≤ 2 * missesGo flushing ∅ requests + 2 :=
  ⟨by decide, by decide, CLRS.OnlineCaching.lru_k_competitive 2 requests (by decide) flushing⟩

example : ∃ σ : List (Fin 3), σ.length = 10 ∧ misses flushing ∅ σ = 10 ∧
    offMisses ∅ (phases 2 σ) ≤ 8 :=
  CLRS.OnlineCaching.caching_lower_bound 2 10 (by decide) flushing

example : misses flushing ∅ [] = 0 ∧ offMisses ∅ (phases 2 ([] : List (Fin 3))) ≤ 3 := by
  obtain ⟨σ, h, hmiss, hphase⟩ := CLRS.OnlineCaching.caching_lower_bound 2 0 (by decide) flushing
  rw [List.length_eq_zero_iff.mp h] at hmiss hphase
  exact ⟨hmiss, hphase⟩

-- A stateful policy is allowed different evictions for equal resident sets.
example (A : Policy (Fin 3) 2) :
    ∃ xs, xs ≠ [] ∧ (3/2 : ℝ) * (offMisses ∅ (phases 2 xs) : ℝ) + 10 <
      (A.misses A.initial xs : ℝ) := by
  obtain ⟨xs, hlen, hgap⟩ := CLRS.OnlineCaching.Policy.no_real_competitive A (by decide)
    (3/2) 10 (by norm_num) (by norm_num)
  exact ⟨xs, List.ne_nil_of_length_pos hlen, hgap⟩
end Cache
