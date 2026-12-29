import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_27

/-! # Chapter 27 flagship trust surface -/

#check CLRS.SkiRental.rentThenBuy_two_competitive
#check CLRS.SearchList.mtf_four_competitive
#check CLRS.OnlineCaching.lru_k_competitive

#assert_axioms CLRS.SkiRental.rentThenBuy_two_competitive
#assert_axioms CLRS.SearchList.mtf_four_competitive
#assert_axioms CLRS.OnlineCaching.lru_k_competitive

example : CLRS.OnlineCaching.lruMisses 2 [] [0, 1, 0, 2] = 3 := by
  decide

#assert_axioms CLRS.OnlineCaching.algorithm_nonempty

example {Page : Type} [DecidableEq Page] {k : Nat} (hk : 0 < k) :
    Nonempty (CLRS.OnlineCaching.Algorithm Page k) :=
  CLRS.OnlineCaching.algorithm_nonempty hk

#assert_axioms CLRS.OnlineCaching.Policy.no_real_competitive
#assert_axioms CLRS.OnlineCaching.Schedule.lru_k_competitive
#assert_axioms CLRS.OnlineCaching.offline_schedule_valid
#assert_axioms CLRS.SkiRental.skiRental_not_competitive_below

#assert_axioms CLRS.Elevator.elevator_sharp_threshold

example (E S : ℝ) (hE : 0 < E) (hES : E < S) :
    0 ≤ S - E ∧
    (∀ t : ℝ, 0 ≤ t → 0 < CLRS.Elevator.optCost E S t ∧
      CLRS.Elevator.cost E S (S - E) t ≤ (2 - E / S) * CLRS.Elevator.optCost E S t) ∧
    (∃ t : ℝ, 0 ≤ t ∧ 0 < CLRS.Elevator.optCost E S t ∧
      CLRS.Elevator.cost E S (S - E) t = (2 - E / S) * CLRS.Elevator.optCost E S t) :=
  CLRS.Elevator.elevator_sharp_threshold E S hE hES

-- §27.2 Maintaining a search list
open CLRS.SearchList in
example {α : Type} [DecidableEq α] (A : Strategy α) (σ L M : List α) :
    L.toFinset = M.toFinset →
      (∀ x ∈ σ, x ∈ L) →
        (∀ (L : List α), ∀ x ∈ L, (A L x).toFinset = L.toFinset) →
          mtfTotalCost σ L ≤
            4 * strategyTotalCost A σ M + 2 * invDist L M :=
  CLRS.SearchList.mtf_four_competitive A σ L M
