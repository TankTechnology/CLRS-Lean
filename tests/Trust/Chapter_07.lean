import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_07

/-! # Chapter 7 flagship trust surface -/

#check CLRS.Chapter07.partitionOnArray_correct
#check CLRS.Chapter07.partitionOnArray_pivot
#check CLRS.Chapter07.partitionOnArray_correct_with_pivot
#check CLRS.Chapter07.lomutoPartition_correct
#check CLRS.Chapter07.lomutoPartition_whole_correct
#check CLRS.Chapter07.quickSort_correct
#check CLRS.Chapter07.Indexed.sort_correct
#check CLRS.Chapter07.Indexed.sort_erase
#check CLRS.Chapter07.Indexed.sort_equal_keys
#check CLRS.Chapter07.Indexed.mean_equal_keys
#check CLRS.Chapter07.Indexed.pivotRank_bijective
#check CLRS.Chapter07.Indexed.program_mean_comparisons
#check CLRS.Chapter07.Indexed.expectedCost_isBigTheta_nlogn
#check CLRS.Chapter07.sum_compared_prob_eq_expectedComparisons
#check CLRS.Chapter07.expectedRunningTime_isBigTheta_nlogn
#check CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_eq
#check CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn
#check CLRS.Chapter07.randomizedQuicksortComparisonCount_eq_quickSortComparisons
#check CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_eq
#check CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn

#assert_axioms CLRS.Chapter07.partitionOnArray_correct
#assert_axioms CLRS.Chapter07.partitionOnArray_pivot
#assert_axioms CLRS.Chapter07.partitionOnArray_correct_with_pivot
#assert_axioms CLRS.Chapter07.lomutoPartition_correct
#assert_axioms CLRS.Chapter07.lomutoPartition_whole_correct
#assert_axioms CLRS.Chapter07.quickSort_correct
#assert_axioms CLRS.Chapter07.Indexed.sort_correct
#assert_axioms CLRS.Chapter07.Indexed.sort_erase
#assert_axioms CLRS.Chapter07.Indexed.sort_equal_keys
#assert_axioms CLRS.Chapter07.Indexed.mean_equal_keys
#assert_axioms CLRS.Chapter07.Indexed.pivotRank_bijective
#assert_axioms CLRS.Chapter07.Indexed.program_mean_comparisons
#assert_axioms CLRS.Chapter07.Indexed.expectedCost_isBigTheta_nlogn
#assert_axioms CLRS.Chapter07.sum_compared_prob_eq_expectedComparisons
#assert_axioms CLRS.Chapter07.expectedRunningTime_isBigTheta_nlogn
#assert_axioms CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_eq
#assert_axioms CLRS.Chapter07.explicitRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn
#assert_axioms CLRS.Chapter07.randomizedQuicksortComparisonCount_eq_quickSortComparisons
#assert_axioms CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_eq
#assert_axioms CLRS.Chapter07.operationalRandomizedQuicksortExpectedComparisons_isBigTheta_nlogn

example : CLRS.Chapter07.quickSort [5, 2, 4, 1, 3] = [1, 2, 3, 4, 5] := by
  decide

open CLRS.Chapter07

example (a : Array Nat) (h : a.toList ≠ []) :
    (partitionOnArray a).1[(partitionOnArray a).2]? = some (a.toList.getLast h) :=
  CLRS.Chapter07.partitionOnArray_pivot a h

example : partitionOnArray #[] = (#[], 0) := by decide

example : partitionOnArray #[3, 2] = (#[2, 3], 0) := by decide

example : PartitionOnArraySpec #[3, 2] (#[2, 3], 0) :=
  partitionOnArray_correct_with_pivot #[3, 2]

-- Index 1 also satisfies the two side bounds, but points to 3 instead of 2.
example : ¬ PartitionOnArraySpec #[3, 2] (#[2, 3], 1) := by
  intro h
  have hpivot := (h.2 (by decide)).2.1
  exact (by decide : (#[2, 3] : Array Nat)[1]? ≠ some 2) hpivot

example : partitionOnArray #[2, 3, 2] = (#[2, 2, 3], 1) := by decide

example (a : Array Nat) (p r : Nat) (hpr : p ≤ r) (hr : r < a.size) :
    let out := lomutoPartition a p r hpr hr
    ((out.array.toList.drop p).take (r + 1 - p)).Perm
      ((a.toList.drop p).take (r + 1 - p)) ∧
    out.comparisons = r - p ∧ out.swaps = out.pivotIndex - p + 1 := by
  have spec := CLRS.Chapter07.lomutoPartition_correct a p r hpr hr
  exact ⟨spec.segment_perm, spec.comparisons, spec.swaps⟩

-- Equal keys move left. The high keys follow swap order, with sentinels
-- outside the segment and a nontrivial final pivot exchange.
example : lomutoPartition #[99, 4, 8, 3, 5, 3, 77] 1 5 =
    ⟨#[99, 3, 3, 4, 5, 8, 77], 2, 4, 2⟩ := by decide

example : lomutoPartition #[9, 2, 8] 1 1 = ⟨#[9, 2, 8], 1, 0, 1⟩ := by decide

example : lomutoPartitionWhole #[] = ⟨#[], 0, 0, 0⟩ := by decide

example : lomutoPartitionWhole #[2, 2, 2] = ⟨#[2, 2, 2], 2, 2, 3⟩ := by decide

example : lomutoPartitionWhole #[3, 2, 1] = ⟨#[1, 2, 3], 0, 2, 1⟩ := by decide

open CLRS.Chapter07.Indexed in
example {a : Array Nat} {lo n : Nat} (fuel : Nat) (hf : n ≤ fuel)
    (hb : lo + n ≤ a.size) (hd : (segment a lo n).Nodup) :
    (program fuel a lo n).mean (fun o => o.comparisons) = expectedComparisons n :=
  CLRS.Chapter07.Indexed.program_mean_comparisons fuel hf hb hd

#assert_axioms CLRS.Probability.Choices.weight_pos
#assert_axioms CLRS.Probability.Choices.weight_sum
#assert_axioms CLRS.Probability.Choices.replay
#assert_axioms CLRS.Probability.Choices.outcome_record
#assert_axioms CLRS.Probability.Choices.expectation_eq_mean
#assert_axioms CLRS.Chapter07.Indexed.trace_comparisons

open CLRS.Chapter07.Indexed in
example {a : Array Nat} {lo n : Nat} (fuel : Nat) (hf : n ≤ fuel)
    (hb : lo + n ≤ a.size) (hd : (segment a lo n).Nodup) :
    (program fuel a lo n).expectation (fun o => o.comparisons) = expectedComparisons n :=
  CLRS.Chapter07.Indexed.trace_comparisons fuel hf hb hd

-- §7.2 Performance of quicksort
#assert_axioms CLRS.Chapter07.quickSortComparisons_quadratic
example (xs : List ℕ) :
    quickSortComparisons xs ≤ xs.length * xs.length :=
  CLRS.Chapter07.quickSortComparisons_quadratic xs

-- §7.4 Analysis of quicksort
example :
    CLRS.Chapter03.isBigTheta expectedRunningTime fun n => ↑n * Real.log ↑n :=
  CLRS.Chapter07.expectedRunningTime_isBigTheta_nlogn

-- §7.3
example :
    ∀ {a : Array ℕ} {lo n : ℕ} (v : ℕ),
      lo + n ≤ a.size →
        CLRS.Chapter07.Indexed.segment a lo n = List.replicate n v →
          ((CLRS.Chapter07.Indexed.program n a lo n).mean fun o => ↑o.comparisons) = ↑(n * (n - 1)) / 2 :=
  CLRS.Chapter07.Indexed.mean_equal_keys

-- §7.3
example :
    ∀ {a : Array ℕ} {lo n : ℕ} (s : CLRS.Probability.Schedule) (hb : lo + n ≤ a.size),
      CLRS.Chapter07.Indexed.Spec a lo n (CLRS.Chapter07.Indexed.sort s a lo n hb) :=
  CLRS.Chapter07.Indexed.sort_correct

-- §7.1
example :
    ∀ (xs : List ℕ),
      CLRS.Chapter07.Ordered (CLRS.Chapter07.quickSort xs) ∧ (CLRS.Chapter07.quickSort xs).Perm xs :=
  CLRS.Chapter07.quickSort_correct

-- §7.3
#assert_axioms CLRS.Chapter07.compared_prob
open scoped Classical in
example :
    ∀ (n i j : ℕ) (hij : i < j) (hjn : j < n),
      ((Finset.filter (CLRS.Chapter07.comparedInQuicksort n i j hij hjn) Finset.univ).card : ℝ) / ↑n.factorial =
        2 / ((j - i + 1 : ℕ) : ℝ) :=
  CLRS.Chapter07.compared_prob

-- §7.3
example :
    ∀ {n : ℕ} (priority : Equiv.Perm (Fin n)),
      CLRS.Chapter07.randomizedQuicksortComparisonCount priority =
        CLRS.Chapter07.quickSortComparisons (CLRS.Chapter07.randomizedQuicksortInput priority) :=
  CLRS.Chapter07.randomizedQuicksortComparisonCount_eq_quickSortComparisons

-- §7.3
#assert_axioms CLRS.Chapter07.Indexed.program_mean_by_key
example :
    ∀ {a : Array ℕ} {lo n : ℕ} (fuel : ℕ),
      n ≤ fuel →
        lo + n ≤ a.size →
          ((CLRS.Chapter07.Indexed.program fuel a lo n).mean fun o => ↑o.comparisons) =
            CLRS.Chapter07.Indexed.keyMean fuel (CLRS.Chapter07.Indexed.segment a lo n) :=
  CLRS.Chapter07.Indexed.program_mean_by_key
