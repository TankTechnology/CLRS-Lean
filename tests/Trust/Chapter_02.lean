import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_02

/-! # Chapter 2 flagship trust surface -/

#check CLRS.Chapter02.insertionSort_sorted
#check CLRS.Chapter02.insertionSortRunningTime_eq_textbook_sum
#check CLRS.Chapter02.insertionSortRunningTime_best_case
#check CLRS.Chapter02.insertionSortRunningTime_worst_case
#check CLRS.Chapter02.mergeSort_perm
#check CLRS.Chapter02.merge_correct
#check CLRS.Chapter02.mergeSortWithCost_eq_mergeSort
#check CLRS.Chapter02.mergeSortWithCost_comparisons_le_work
#check CLRS.Chapter02.mergeSortWork_recurrence
#check CLRS.Chapter02.mergeSortWork_isBigTheta_nlogn
#check CLRS.Chapter02.MergeSortRecurrence.theta_n_log_n_all_inputs

#assert_axioms CLRS.Chapter02.insertionSort_sorted
#assert_axioms CLRS.Chapter02.insertionSortRunningTime_eq_textbook_sum
#assert_axioms CLRS.Chapter02.insertionSortRunningTime_best_case
#assert_axioms CLRS.Chapter02.insertionSortRunningTime_worst_case
#assert_axioms CLRS.Chapter02.mergeSort_perm
#assert_axioms CLRS.Chapter02.merge_correct
#assert_axioms CLRS.Chapter02.mergeSortWithCost_eq_mergeSort
#assert_axioms CLRS.Chapter02.mergeSortWithCost_comparisons_le_work
#assert_axioms CLRS.Chapter02.mergeSortWork_recurrence
#assert_axioms CLRS.Chapter02.mergeSortWork_isBigTheta_nlogn
#assert_axioms CLRS.Chapter02.MergeSortRecurrence.theta_n_log_n_all_inputs

example (xs : List Nat) :
    (CLRS.Chapter02.mergeSortWithCost xs).comparisons ≤
      (CLRS.Chapter02.mergeSortWithCost xs).work :=
  CLRS.Chapter02.mergeSortWithCost_comparisons_le_work xs

example : CLRS.Chapter02.insertionSort [5, 2, 4, 1, 3] = [1, 2, 3, 4, 5] := by
  decide

example : CLRS.Chapter02.mergeSort [5, 2, 4, 1, 3] = [1, 2, 3, 4, 5] := by
  norm_num [CLRS.Chapter02.mergeSort, List.mergeSort]

example : CLRS.Chapter02.merge [1, 4, 7] [2, 3, 9] = [1, 2, 3, 4, 7, 9] := by
  norm_num [CLRS.Chapter02.merge, CLRS.Chapter02.mergeWithCost]

example : (CLRS.Chapter02.mergeSortWithCost [5, 2, 4, 1, 3]).value =
    [1, 2, 3, 4, 5] := by
  norm_num [CLRS.Chapter02.mergeSortWithCost, CLRS.Chapter02.mergeWithCost]

#check CLRS.Chapter02.insertionSortComparisons_le_worst
#check CLRS.Chapter02.insertionSortComparisons_worst_input
#check CLRS.Chapter02.insertionSortWorstComparisons_isGreatest
#check CLRS.Chapter02.insertionSortComparisons_worst_case_theta

#assert_axioms CLRS.Chapter02.insertionSortComparisons_le_worst
#assert_axioms CLRS.Chapter02.insertionSortComparisons_worst_input
#assert_axioms CLRS.Chapter02.insertionSortWorstComparisons_isGreatest
#assert_axioms CLRS.Chapter02.insertionSortComparisons_worst_case_theta

open CLRS.Chapter02

example (costs : InsertionSortLineCosts) (n : Nat) (t : Nat → Nat) :
    insertionSortRunningTime costs n t =
      costs.c₁ * n + costs.c₂ * (n - 1) + costs.c₄ * (n - 1) +
      costs.c₅ * insertionSortWhileTestSum n t +
      costs.c₆ * insertionSortBodyIterationSum n t +
      costs.c₇ * insertionSortBodyIterationSum n t + costs.c₈ * (n - 1) :=
  CLRS.Chapter02.insertionSortRunningTime_eq_textbook_sum costs n t

example (n : Nat) : IsGreatest
    {c | ∃ xs : List Nat, xs.length = n ∧ insertionSortComparisons xs = c}
    (insertionSortWorstComparisons n) :=
  CLRS.Chapter02.insertionSortWorstComparisons_isGreatest n

-- §2.1 Insertion sort
example (xs : List ℕ) :
    Ordered (insertionSort xs) :=
  CLRS.Chapter02.insertionSort_sorted xs

#assert_axioms CLRS.Chapter02.insertionSort_perm
example (xs : List ℕ) :
    (insertionSort xs).Perm xs :=
  CLRS.Chapter02.insertionSort_perm xs

-- §2.3
#assert_axioms CLRS.Chapter02.mergeSortWithCost_correct
example :
    ∀ (xs : List ℕ),
      (CLRS.Chapter02.mergeSortWithCost xs).value.SortedLE ∧ (CLRS.Chapter02.mergeSortWithCost xs).value.Perm xs :=
  CLRS.Chapter02.mergeSortWithCost_correct

-- §2.3
example :
    CLRS.Chapter03.isBigTheta (fun n => ↑(CLRS.Chapter02.mergeSortWork n)) fun n => ↑n * Real.log ↑n :=
  CLRS.Chapter02.mergeSortWork_isBigTheta_nlogn

-- §2.3
example :
    ∀ {left right : List ℕ},
      left.SortedLE →
        right.SortedLE →
          (CLRS.Chapter02.merge left right).SortedLE ∧
            (CLRS.Chapter02.merge left right).Perm (left ++ right) ∧
              (CLRS.Chapter02.mergeWithCost left right).comparisons ≤ left.length + right.length ∧
                (CLRS.Chapter02.mergeWithCost left right).outputWrites = left.length + right.length :=
  CLRS.Chapter02.merge_correct

-- §2.2
#assert_axioms CLRS.Chapter02.InsertionTrace.line_counts
example :
    ∀ (xs : List ℕ),
      CLRS.Chapter02.InsertionTrace.counts xs =
        CLRS.Chapter02.insertionSortLineCounts xs.length (CLRS.Chapter02.InsertionTrace.testsAt xs) :=
  CLRS.Chapter02.InsertionTrace.line_counts

-- §2.2
#assert_axioms CLRS.Chapter02.InsertionTrace.run_correct
example :
    ∀ (xs : List ℕ), (CLRS.Chapter02.InsertionTrace.run xs).output = CLRS.Chapter02.insertionSort xs :=
  CLRS.Chapter02.InsertionTrace.run_correct
