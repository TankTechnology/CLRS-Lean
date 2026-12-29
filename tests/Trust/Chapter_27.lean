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

-- §27.3
example :
    ∀ {k : ℕ} (A : CLRS.OnlineCaching.Policy (Fin (k + 1)) k),
      0 < k →
        ∀ (c b : ℝ),
          0 ≤ c →
            c < ↑k →
              ∃ xs,
                0 < xs.length ∧
                  c * ↑(CLRS.OnlineCaching.offMisses ∅ (CLRS.OnlineCaching.phases k xs)) + b <
                    ↑(A.misses A.initial xs) :=
  CLRS.OnlineCaching.Policy.no_real_competitive

-- §27.3
#assert_axioms CLRS.OnlineCaching.caching_lower_bound
example :
    ∀ (k N : ℕ),
      0 < k →
        ∀ (A : CLRS.OnlineCaching.Algorithm (Fin (k + 1)) k),
          ∃ σ,
            σ.length = N ∧
              CLRS.OnlineCaching.misses A ∅ σ = N ∧
                CLRS.OnlineCaching.offMisses ∅ (CLRS.OnlineCaching.phases k σ) ≤ N / k + k + 1 :=
  CLRS.OnlineCaching.caching_lower_bound

-- §27.3
example :
    ∀ {Page : Type} [DecidableEq Page] (k : ℕ) (σ : List Page),
      0 < k →
        ∀ (A : CLRS.OnlineCaching.Algorithm Page k),
          CLRS.OnlineCaching.lruMissesGo k [] σ ≤ k * CLRS.OnlineCaching.missesGo A ∅ σ + k :=
  CLRS.OnlineCaching.lru_k_competitive

-- §27.1
example :
    ∀ (r p : ℝ) {a : ℕ}, 0 < r → 0 < p → ↑a * r < p → p ≤ ↑(a + 1) * r → CLRS.SkiRental.IsCompetitive r p 2 a :=
  CLRS.SkiRental.rentThenBuy_two_competitive

-- §27.1
#assert_axioms CLRS.SkiRental.skiRental_lower_bound
example :
    ∀ (r p : ℝ),
      0 < r →
        0 < p →
          ∀ (s : CLRS.SkiRental.Strategy),
            ∃ T,
              0 < T ∧
                0 < CLRS.SkiRental.optCost r p T ∧
                  (2 - r / p) * CLRS.SkiRental.optCost r p T ≤ CLRS.SkiRental.onlineCost r p s T :=
  CLRS.SkiRental.skiRental_lower_bound

-- §27.2
#assert_axioms CLRS.SearchList.invDist_minimum
example :
    ∀ {α : Type} [DecidableEq α] {L M : List α},
      L.Nodup → L.Perm M → IsLeast {n | CLRS.SearchList.Walk L M n} (CLRS.SearchList.invDist L M) :=
  CLRS.SearchList.invDist_minimum

-- §27.2
#assert_axioms CLRS.SearchList.trace_competitive
example :
    ∀ {α : Type} [DecidableEq α] {L M : List α} {i : ℕ} {xs : List α},
      CLRS.SearchList.Trace xs M i →
        L.Nodup → L.Perm M → CLRS.SearchList.scanPull xs L ≤ 4 * i + 2 * CLRS.SearchList.invDist L M :=
  CLRS.SearchList.trace_competitive
