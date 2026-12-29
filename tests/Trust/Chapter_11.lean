import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_11

/-! # Chapter 11 flagship trust surface -/

#check CLRS.Chapter11.affineHashMod_isUniversal
#check CLRS.Chapter11.uniformProbeTailProbability_eq_probeTail
#check CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_eq
#check CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_le
#check CLRS.Chapter11.uniformSuccessfulExpectedProbes_le_ln
#check CLRS.Chapter11.expectedSuccessfulProbes_le_ln
#check CLRS.Chapter11.perfectHash_expected_total_space_lt_2n

#assert_axioms CLRS.Chapter11.affineHashMod_isUniversal
#assert_axioms CLRS.Chapter11.uniformProbeTailProbability_eq_probeTail
#assert_axioms CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_eq
#assert_axioms CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_le
#assert_axioms CLRS.Chapter11.uniformSuccessfulExpectedProbes_le_ln
#assert_axioms CLRS.Chapter11.expectedSuccessfulProbes_le_ln
#assert_axioms CLRS.Chapter11.perfectHash_expected_total_space_lt_2n

example : CLRS.Chapter11.divisionHash 10 42 = 2 := by
  decide

#check CLRS.Chapter11.PerfectConstruction.buildTrace_attempts
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTrace_attempts
#check CLRS.Chapter11.PerfectConstruction.tableOfBuild_search
#assert_axioms CLRS.Chapter11.PerfectConstruction.tableOfBuild_search
#check CLRS.Chapter11.PerfectConstruction.buildTwoLevel_success
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTwoLevel_success
#check CLRS.Chapter11.PerfectConstruction.buildTwoLevel_stores
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTwoLevel_stores
#check CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_le_budget
#assert_axioms CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_le_budget
#check CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_lt
#assert_axioms CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_lt

#check CLRS.Chapter11.PerfectConstruction.buildTwoLevel_recovers_original
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTwoLevel_recovers_original

#check CLRS.Chapter11.PerfectConstruction.buildIndexed_space
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_space
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_work
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_work
#check CLRS.Chapter11.PerfectConstruction.expected_buildIndexed_work_lt
#assert_axioms CLRS.Chapter11.PerfectConstruction.expected_buildIndexed_work_lt
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_lookup
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_lookup
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey_probes
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey_probes

open CLRS.Chapter11.PerfectConstruction in
example {n t : Nat} {K : Type} [DecidableEq K] (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (keys : Vector K n)
    (encode : K → Option (Fin n)) (h : ∀ i : Fin n, encode keys[i.val] = some i) (x : K) :
    ((buildIndexed a A).lookupKey keys encode x).1 = some x ↔ ∃ i : Fin n, keys[i.val] = x :=
  CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey a A keys encode h x

universe u

-- §11.1 Direct-address tables
#assert_axioms CLRS.Chapter11.search_delete_other
open CLRS.Chapter11 in
example {V : Type u} {key other : ℕ} :
    other ≠ key →
      ∀ (T : DirectAddressTable V),
        directSearch (directDelete key T) other =
          directSearch T other :=
  CLRS.Chapter11.search_delete_other

-- §11.2 Hash tables
#assert_axioms CLRS.Chapter11.universal_expected_search_cost
open CLRS.Chapter11 in
example {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m n : ℕ}
    (H : ι → K → Fin m) :
    IsUniversal H →
      ∀ (x : K) (k : Fin n → K),
        (∀ (i : Fin n), k i ≠ x) →
          (CLRS.Probability.fintypeExpect fun t =>
              1 + ∑ i, CLRS.Probability.indicator (H t x = H t (k i))) ≤
            1 + ↑n / ↑m :=
  CLRS.Chapter11.universal_expected_search_cost H

-- §11.3 Hash functions
open CLRS.Chapter11 in
example (p m : ℕ) [NeZero p] [NeZero m] :
    Nat.Prime p → IsUniversal (affineHashMod p m) :=
  CLRS.Chapter11.affineHashMod_isUniversal p m

-- §11.4 Open addressing
open CLRS.Chapter11 in
example {m : ℕ} (occupied : Finset (Fin m)) :
    occupied.card < m →
      (CLRS.Probability.fintypeExpect fun σ =>
          ↑(uniformUnsuccessfulProbeCount occupied σ)) ≤
        1 / (1 - openLoadFactor m occupied.card) :=
  CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_le occupied

universe depthU1 depthU2

-- §11.5
example :
    ∀ {n t : ℕ} {K : Type} [DecidableEq K] (a : Fin n → Fin n)
      (A :
        (j : Fin n) →
          Fin t → CLRS.Chapter11.PerfectConstruction.Hash (CLRS.Chapter11.PerfectConstruction.bucketCard a j))
      (keys : Vector K n) (encode : K → Option (Fin n)) (x : K),
      ((CLRS.Chapter11.PerfectConstruction.buildIndexed a A).lookupKey keys encode x).2 ≤ 6 :=
  CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey_probes

-- §11.5
example :
    ∀ {n : ℕ},
      0 < n →
        ∀ (t : ℕ),
          (CLRS.Probability.fintypeExpect fun a : Fin n → Fin n =>
              CLRS.Probability.fintypeExpect fun A : (j : Fin n) → Fin t →
                  CLRS.Chapter11.PerfectConstruction.Hash (CLRS.Chapter11.PerfectConstruction.bucketCard a j) =>
                ↑(CLRS.Chapter11.PerfectConstruction.buildIndexed a A).work) <
            50 * ↑n :=
  CLRS.Chapter11.PerfectConstruction.expected_buildIndexed_work_lt

-- §11.2
#assert_axioms CLRS.Chapter11.expectedRandomSuccessfulSearchCost
example :
    ∀ {m n : ℕ},
      0 < m →
        0 < n →
          (CLRS.Probability.fintypeExpect fun a : Fin n → Fin m => CLRS.Chapter11.averageSuccessfulSearchCost a) =
            1 + (↑n - 1) / (2 * ↑m) :=
  CLRS.Chapter11.expectedRandomSuccessfulSearchCost

-- §11.4
#assert_axioms CLRS.Chapter11.doubleHashProbe_bijective
example :
    ∀ {m : ℕ} (h1 h2 : ZMod m), IsUnit h2 → Function.Bijective (CLRS.Chapter11.doubleHashProbe h1 h2) :=
  CLRS.Chapter11.doubleHashProbe_bijective

-- §11.4
#assert_axioms CLRS.Chapter11.openSearch_openInsert
example :
    ∀ {S : Type depthU1} {K : Type depthU2} [DecidableEq S] [DecidableEq K] (T : S → Option K)
      (order : List S) (k : K),
      order.Nodup →
        (∃ s ∈ order, T s = Option.none) →
          CLRS.Chapter11.openSearch (CLRS.Chapter11.openInsert T order k) order k = Bool.true :=
  CLRS.Chapter11.openSearch_openInsert

-- §11.5
example :
    ∀ {n : ℕ},
      0 < n →
        ∀ (t : ℕ),
          (CLRS.Probability.fintypeExpect fun a : Fin n → Fin n =>
              CLRS.Probability.fintypeExpect fun A : (j : Fin n) → Fin t →
                  CLRS.Chapter11.PerfectConstruction.Hash (CLRS.Chapter11.PerfectConstruction.bucketCard a j) =>
                ↑(CLRS.Chapter11.PerfectConstruction.buildTwoLevel a A).work) <
            45 * ↑n :=
  CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_lt

-- §11.5
#assert_axioms CLRS.Chapter11.ExternalKeys.build_lookup
example :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (xs : List (ZMod p)) (t : CLRS.Chapter11.ExternalKeys.Seed p)
      (tapes : Fin xs.length → List (CLRS.Chapter11.ExternalKeys.Seed p)) (x : ZMod p),
      xs.Nodup →
        ((CLRS.Chapter11.ExternalKeys.lookup (CLRS.Chapter11.ExternalKeys.build xs t tapes) x).found = Bool.true ↔
          x ∈ xs) :=
  CLRS.Chapter11.ExternalKeys.build_lookup

-- §11.5
#assert_axioms CLRS.Chapter11.ExternalKeys.expected_space
example :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (xs : List (ZMod p)),
      xs.Nodup →
        ∀
          (tapes :
            CLRS.Chapter11.ExternalKeys.Seed p → Fin xs.length → List (CLRS.Chapter11.ExternalKeys.Seed p)),
          (CLRS.Probability.fintypeExpect fun t => ↑(CLRS.Chapter11.ExternalKeys.build xs t (tapes t)).space) ≤
            3 * ↑xs.length :=
  CLRS.Chapter11.ExternalKeys.expected_space

-- §11.5
#assert_axioms CLRS.Chapter11.ExternalKeys.fallback_probability
example :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (xs : List (ZMod p)),
      xs.Nodup →
        ∀ (k : ℕ),
          (CLRS.Probability.fintypeExpect fun tape : Fin k → CLRS.Chapter11.ExternalKeys.Seed p =>
              CLRS.Probability.indicator
                (∀ (i : Fin k), CLRS.Chapter11.ExternalKeys.passes xs (tape i) ≠ Bool.true)) ≤
            (1 / 2) ^ k :=
  CLRS.Chapter11.ExternalKeys.fallback_probability

-- §11.5
#assert_axioms CLRS.Chapter11.ExternalKeys.retry_cost_tail
example :
    ∀ {p : ℕ} [Fact (Nat.Prime p)] (xs : List (ZMod p)),
      xs.Nodup →
        xs ≠ [] →
          ∀ (k : ℕ),
            (CLRS.Probability.fintypeExpect fun tape : Fin k → CLRS.Chapter11.ExternalKeys.Seed p =>
                CLRS.Probability.indicator
                  (k * xs.length < (CLRS.Chapter11.ExternalKeys.retry xs (List.ofFn tape)).2)) ≤
              (1 / 2) ^ k :=
  CLRS.Chapter11.ExternalKeys.retry_cost_tail
