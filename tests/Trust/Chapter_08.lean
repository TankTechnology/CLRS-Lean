import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_08

/-! # Chapter 8 flagship trust surface -/

#check CLRS.Chapter08.comparisonSort_worstCase_lowerBound
#check CLRS.Chapter08.MutableOutput.countingSortArrayCost_bigO
#check CLRS.Chapter08.expectedBucketSortByRankCost_isBigO

#assert_axioms CLRS.Chapter08.comparisonSort_worstCase_lowerBound
#assert_axioms CLRS.Chapter08.MutableOutput.countingSortArrayCost_bigO
#assert_axioms CLRS.Chapter08.expectedBucketSortByRankCost_isBigO

example : CLRS.Chapter08.countingSortBy 5 id [5, 2, 4, 1, 3] = [1, 2, 3, 4, 5] := by
  decide

-- Repair #351: actual returned values and counters.
#assert_axioms CLRS.Chapter08.SortTree.runWithCost_result
#assert_axioms CLRS.Chapter08.comparisonSort_exists_run_lowerBound
#assert_axioms CLRS.Chapter08.CountingExecution.execute_result
#assert_axioms CLRS.Chapter08.CountingExecution.execute_controllerVisits
#assert_axioms CLRS.Chapter08.CountingExecution.execute_indexedWork
#assert_axioms CLRS.Chapter08.MutableOutput.countingSortArray_eq_scatter
#assert_axioms CLRS.Chapter08.radixSortByWithCost_cost_eq
#assert_axioms CLRS.Chapter08.radixSortByWithIndexedWork_cost_eq
#assert_axioms CLRS.Chapter08.BucketExecution.insertionWithCost_work_le_sq
#assert_axioms CLRS.Chapter08.bucketSortByRank_correct
#assert_axioms CLRS.Chapter08.bucketSortByRankWithCost_work_le
#assert_axioms CLRS.Chapter08.expectedBucketExecutionWork_isBigO

#assert_axioms CLRS.Chapter08.expectedBucketExecutionWork_le

open CLRS.Chapter08 in
example (n : Nat) (hn : 0 < n) (rank : (Fin n → Fin n) → Fin n → Nat) :
    CLRS.Probability.fintypeExpect (fun a : Fin n → Fin n =>
      ((bucketSortByRankWithCost n (fun i => (a i : Nat)) (rank a)
        (List.finRange n)).2 : ℝ)) ≤ 12 * (n : ℝ) :=
  CLRS.Chapter08.expectedBucketExecutionWork_le n hn rank

universe u

-- §8.1 Lower bounds for sorting
open CLRS.Chapter08 in
example (n : ℕ) :
    2 ≤ n →
      ∀ {T : SortTree n},
        CorrectSort T → ∃ π, ↑n / 2 * Real.logb 2 ↑n ≤ ↑(T.runWithCost π).2 :=
  CLRS.Chapter08.comparisonSort_exists_run_lowerBound n

-- §8.2 Counting sort
#assert_axioms CLRS.Chapter08.MutableOutput.countingSortArray_correct
open CLRS.Chapter08 in
example {α : Type u} [DecidableEq α] (maxKey : ℕ) (key : α → ℕ) (xs : List α) :
    AllKeysLe key xs maxKey →
      OrderedBy key
          (MutableOutput.countingSortArray maxKey key xs).toList ∧
        (∀ (k : ℕ),
            bucket key
                (MutableOutput.countingSortArray maxKey key xs).toList k =
              bucket key xs k) ∧
          (∀ (x : α),
              x ∈ (MutableOutput.countingSortArray maxKey key xs).toList ↔
                x ∈ xs) ∧
            (MutableOutput.countingSortArray maxKey key xs).toList.Perm xs :=
  CLRS.Chapter08.MutableOutput.countingSortArray_correct maxKey key xs

#assert_axioms CLRS.Chapter08.MutableOutput.countingSortArray_indexedWork_le
open CLRS.Chapter08 in
example {α : Type u} [DecidableEq α] (maxKey : ℕ) (key : α → ℕ) (xs : List α) :
    AllKeysLe key xs maxKey →
      (CountingExecution.execute maxKey key xs).indexedWork ≤
        6 * (xs.length + maxKey + 1) :=
  CLRS.Chapter08.MutableOutput.countingSortArray_indexedWork_le maxKey key xs

-- §8.3 Radix sort
#assert_axioms CLRS.Chapter08.radixSortNatBy_correct_keyOrdered_of_bounded
open CLRS.Chapter08 in
example {α : Type u} [DecidableEq α] (base digitCount : ℕ) (key : α → ℕ) (xs : List α) :
    0 < base →
      (∀ x ∈ xs, key x < base ^ digitCount) →
        OrderedBy key (radixSortNatBy base digitCount key xs) ∧
          (∀ (sample : α),
              digitClass (baseDigitsLow base digitCount key)
                  sample (radixSortNatBy base digitCount key xs) =
                digitClass (baseDigitsLow base digitCount key)
                  sample xs) ∧
            (∀ (x : α), x ∈ radixSortNatBy base digitCount key xs ↔ x ∈ xs) ∧
              (radixSortNatBy base digitCount key xs).Perm xs :=
  CLRS.Chapter08.radixSortNatBy_correct_keyOrdered_of_bounded base digitCount key xs

#assert_axioms CLRS.Chapter08.radixSortNatBy_cost_eq
open CLRS.Chapter08 in
example {α : Type u} [DecidableEq α] (base digitCount : ℕ) (key : α → ℕ) (xs : List α) :
    0 < base →
      (radixSortByWithCost (base - 1)
            (baseDigitsLow base digitCount key) xs).2 =
        radixSortNatByCost base digitCount xs.length :=
  CLRS.Chapter08.radixSortNatBy_cost_eq base digitCount key xs

-- §8.3
#assert_axioms CLRS.Chapter08.baseDigitsLow_value_eq_mod_pow
example :
    ∀ {α : Type u} (base digitCount : ℕ) (key : α → ℕ) (x : α),
      Nat.ofDigits base (List.map (fun digit => digit x) (CLRS.Chapter08.baseDigitsLow base digitCount key)) =
        key x % base ^ digitCount :=
  CLRS.Chapter08.baseDigitsLow_value_eq_mod_pow

-- §8.3
example :
    ∀ {α : Type u} [DecidableEq α] (maxDigit : ℕ) (digitsLow : List (α → ℕ)) (xs : List α),
      CLRS.Chapter08.AllDigitsLe digitsLow xs maxDigit →
        (CLRS.Chapter08.radixSortByWithIndexedWork maxDigit digitsLow xs).2 =
          digitsLow.length * (6 * xs.length + 2 * (maxDigit + 1)) :=
  CLRS.Chapter08.radixSortByWithIndexedWork_cost_eq

-- §8.4
example :
    ∀ {α : Type u} [DecidableEq α] (bucketCount : ℕ) (bucketOf rank : α → ℕ) (xs : List α),
      CLRS.Chapter08.AllKeysLt bucketOf xs bucketCount →
        (∀ {x y : α}, bucketOf x < bucketOf y → rank x ≤ rank y) →
          CLRS.Chapter08.OrderedBy rank (CLRS.Chapter08.bucketSortByRank bucketCount bucketOf rank xs) ∧
            (∀ (x : α), x ∈ CLRS.Chapter08.bucketSortByRank bucketCount bucketOf rank xs ↔ x ∈ xs) ∧
              (CLRS.Chapter08.bucketSortByRank bucketCount bucketOf rank xs).Perm xs :=
  CLRS.Chapter08.bucketSortByRank_correct

-- §8.4
#assert_axioms CLRS.Chapter08.expectedBucketQuadraticCost_eq_secondMoment
example :
    ∀ {m n : ℕ},
      0 < m →
        (CLRS.Probability.fintypeExpect fun a : Fin n → Fin m => CLRS.Chapter08.bucketSecondMoment a) =
          CLRS.Chapter08.expectedBucketQuadraticCost m n :=
  CLRS.Chapter08.expectedBucketQuadraticCost_eq_secondMoment

-- §8.1
#assert_axioms CLRS.Chapter08.comparisonSort_exists_run_robbins
example :
    ∀ {n : ℕ},
      1 ≤ n →
        ∀ {T : CLRS.Chapter08.SortTree n},
          CLRS.Chapter08.CorrectSort T →
            ∃ π, (CLRS.Chapter03.factorialLogMain n + 1 / (12 * ↑n + 1)) / Real.log 2 < ↑(T.runWithCost π).2 :=
  CLRS.Chapter08.comparisonSort_exists_run_robbins

-- §8.4
#assert_axioms CLRS.Chapter08.collisionFamily_work_le
example :
    ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {m n : ℕ},
      0 < m →
        ∀ (assign : Ω → Fin n → Fin m),
          CLRS.Chapter08.CollisionBound assign →
            ∀ (rank : Ω → Fin n → ℕ),
              (CLRS.Probability.fintypeExpect fun seed =>
                  ↑(CLRS.Chapter08.bucketSortByRankWithCost m (fun i => ↑(assign seed i)) (rank seed)
                        (List.finRange n)).2) ≤
                2 * ↑m + 8 * ↑n + 2 * ↑n * (↑n - 1) / ↑m :=
  CLRS.Chapter08.collisionFamily_work_le
