import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_09

/-! # Chapter 9 flagship trust surface -/

#check CLRS.Chapter09.minMax?_correct
#check CLRS.Chapter09.randomizedSelectExpectedCost_linear_bound
#check CLRS.Chapter09.PositionSelect.partition_correct
#check CLRS.Chapter09.PositionSelect.select_correct
#check CLRS.Chapter09.PositionSelect.select_success
#check CLRS.Chapter09.PositionSelect.select_erase
#check CLRS.Chapter09.PositionSelect.position_average_eq_rank
#check CLRS.Chapter09.PositionSelect.mean_scanned
#check CLRS.Chapter09.PositionSelect.expectedScans_linear
#check CLRS.Chapter09.PositionSelect.expectedComparisons_linear
#check CLRS.Chapter09.recursiveMedianOfMediansComparisonCost_linear_bound

#assert_axioms CLRS.Chapter09.minMax?_correct
#assert_axioms CLRS.Chapter09.randomizedSelectExpectedCost_linear_bound
#assert_axioms CLRS.Chapter09.PositionSelect.partition_correct
#assert_axioms CLRS.Chapter09.PositionSelect.select_correct
#assert_axioms CLRS.Chapter09.PositionSelect.select_success
#assert_axioms CLRS.Chapter09.PositionSelect.select_erase
#assert_axioms CLRS.Chapter09.PositionSelect.position_average_eq_rank
#assert_axioms CLRS.Chapter09.PositionSelect.mean_scanned
#assert_axioms CLRS.Chapter09.PositionSelect.expectedScans_linear
#assert_axioms CLRS.Chapter09.PositionSelect.expectedComparisons_linear
#assert_axioms CLRS.Chapter09.recursiveMedianOfMediansComparisonCost_linear_bound

example : CLRS.Chapter09.selectByRank? 2 [5, 2, 4, 1, 3] = some 3 := by
  norm_num [CLRS.Chapter09.selectByRank?, CLRS.Chapter09.sortedCopy, List.mergeSort]

example (k : Nat) (xs : List Nat) :
    CLRS.Chapter09.PositionSelect.expectedComparisons k xs ≤ 8 * xs.length :=
  CLRS.Chapter09.PositionSelect.expectedComparisons_linear k xs

#assert_axioms CLRS.Chapter09.PositionSelect.trace_scans

open CLRS.Chapter09.PositionSelect in
example (k : Nat) (xs : List Nat) :
    ((program xs.length k xs).expectation (fun o => o.scanned) : ℝ) ≤ 4 * xs.length :=
  CLRS.Chapter09.PositionSelect.trace_scans k xs

-- §9.1 Minimum and maximum
open CLRS.Chapter09 in
example {xs : List ℕ} {result : MinMaxResult} :
    minMax? xs = some result → MinMaxCertificate xs result :=
  CLRS.Chapter09.minMax?_correct

#assert_axioms CLRS.Chapter09.minMax?_comparisons_le
open CLRS.Chapter09 in
example {xs : List ℕ} {result : MinMaxResult} :
    minMax? xs = some result → result.comparisons ≤ 3 * (xs.length / 2) :=
  CLRS.Chapter09.minMax?_comparisons_le

-- §9.3 Selection in worst-case linear time
open CLRS.Chapter09 in
example (k : ℕ) (xs : List ℕ) :
    recursiveMedianOfMediansComparisonCost k xs ≤ 100 * xs.length :=
  CLRS.Chapter09.recursiveMedianOfMediansComparisonCost_linear_bound k xs

#assert_axioms CLRS.Chapter09.recursiveMedianOfMediansSelect?_correct
open CLRS.Chapter09 in
example {k : ℕ} {xs : List ℕ} {x : ℕ} :
    recursiveMedianOfMediansSelect? k xs = some x →
      RankCertificate xs k x :=
  CLRS.Chapter09.recursiveMedianOfMediansSelect?_correct

-- §9.2
example :
    ∀ (s : CLRS.Probability.Schedule) {k : ℕ} {xs : List ℕ},
      k < xs.length →
        ∃ x ∈ xs,
          (CLRS.Chapter09.PositionSelect.select s k xs).value = Option.some x ∧
            CLRS.Chapter09.RankCertificate xs k x :=
  CLRS.Chapter09.PositionSelect.select_success

-- §9.3
#assert_axioms CLRS.Chapter09.recursiveMedianOfMediansPivot?_partition_size_bound
example :
    ∀ {xs : List ℕ} {pivot : ℕ},
      CLRS.Chapter09.recursiveMedianOfMediansPivot? xs = Option.some pivot →
        10 * CLRS.Chapter09.ltCount pivot xs ≤ 7 * xs.length + 12 ∧
          10 * CLRS.Chapter09.gtCount pivot xs ≤ 7 * xs.length + 12 :=
  CLRS.Chapter09.recursiveMedianOfMediansPivot?_partition_size_bound

-- §9.3
#assert_axioms CLRS.Chapter09.recursiveMedianOfMediansSelect?_isSome_of_lt
example :
    ∀ {k : ℕ} {xs : List ℕ},
      k < xs.length → ∃ x, CLRS.Chapter09.recursiveMedianOfMediansSelect? k xs = Option.some x :=
  CLRS.Chapter09.recursiveMedianOfMediansSelect?_isSome_of_lt

-- §9.3
#assert_axioms CLRS.Chapter09.MeasuredSelect.select_correct
example :
    ∀ {k : ℕ} {xs : List ℕ},
      k < xs.length →
        ∃ x,
          (CLRS.Chapter09.MeasuredSelect.select k xs).value = Option.some x ∧
            CLRS.Chapter09.RankCertificate xs k x ∧
              (CLRS.Chapter09.MeasuredSelect.select k xs).comparisons ≤ 200 * xs.length :=
  CLRS.Chapter09.MeasuredSelect.select_correct
