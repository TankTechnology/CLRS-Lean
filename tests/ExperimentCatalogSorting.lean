import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.CatalogSorting
import CLRSLean.Experiments.CatalogSelection
import CLRSLean.FourthEdition.Chapter_06
import CLRSLean.FourthEdition.Chapter_07
import CLRSLean.FourthEdition.Chapter_09

/-! # Measured sorting and selection entry points

Each example evaluates a nonempty run. The axiom checks concern the general
theorems, independently of the concrete regression calculations.
-/

namespace ExperimentCatalog.Sorting

#assert_axioms CLRS.Chapter02.InsertionTrace.run_correct
#assert_axioms CLRS.Chapter02.InsertionTrace.run_comparisons_le

example : let r := CLRS.Chapter02.InsertionTrace.run [3, 1, 2]
    r.output = [1, 2, 3] ∧ (r.trace.map (·.comparisons)).sum = 3 := by decide

#assert_axioms CLRS.Chapter02.mergeSortWithCost_correct
#assert_axioms CLRS.Chapter02.mergeSortWithCost_comparisons_le_work

example : let r := CLRS.Chapter02.mergeSortWithCost [3, 1, 2]
    r.value = [1, 2, 3] ∧ r.comparisons = 3 ∧ r.outputWrites = 5 := by native_decide

#assert_axioms CLRS.Chapter06.arrayBuildMaxHeapWithCost_correct
#assert_axioms CLRS.Chapter06.arrayBuildMaxHeapWithCost_cost_le_linear

example : CLRS.Chapter06.arrayBuildMaxHeapWithCost [1, 8, 5, 4, 7, 3] =
    ([8, 7, 5, 4, 1, 3], 5) := by decide

#assert_axioms CLRS.Chapter06.arrayHeapSortInPlaceWithCost_correct_and_log_cost
#assert_axioms CLRS.Chapter06.arrayHeapSortInPlaceWithCost_cost_le_log

example : CLRS.Chapter06.arrayHeapSortInPlaceWithCost [1, 8, 5, 4, 7, 3] =
    ([1, 3, 4, 5, 7, 8], 20) := by native_decide

#assert_axioms CLRS.Chapter07.lomutoPartition_correct

example : let r := CLRS.Chapter07.lomutoPartition #[7, 3, 5, 3, 9] 1 3
    r.array = #[7, 3, 3, 5, 9] ∧ r.comparisons = 2 := by decide

private def varied : CLRS.Probability.Schedule := fun k n h => ⟨k % n, Nat.mod_lt k h⟩
private def first : CLRS.Probability.Schedule := fun _ _ h => ⟨0, h⟩

#assert_axioms CLRS.Chapter07.Indexed.sort_correct

-- Same input, same answer, different work under the two pivot schedules.
example : CLRS.Chapter07.Indexed.sort varied #[1, 2, 3, 4, 5] 0 5 =
    ⟨#[1, 2, 3, 4, 5], 8, 7⟩ ∧
    CLRS.Chapter07.Indexed.sort first #[1, 2, 3, 4, 5] 0 5 =
    ⟨#[1, 2, 3, 4, 5], 10, 8⟩ := by decide

#assert_axioms CLRS.Chapter08.CountingExecution.execute_correct
#assert_axioms CLRS.Chapter08.CountingExecution.execute_indexedWork

example : let r := CLRS.Chapter08.CountingExecution.execute 1 Prod.fst [(1, 3), (0, 5), (1, 2)]
    r.output.toList = [(0, 5), (1, 3), (1, 2)] ∧ r.indexedWork = 22 := by native_decide

#assert_axioms CLRS.Chapter08.radixSortByWithIndexedWork_correct
#assert_axioms CLRS.Chapter08.radixSortByWithIndexedWork_cost_eq

example : CLRS.Chapter08.radixSortByWithIndexedWork 9 (CLRS.Chapter08.baseDigitsLow 10 2 id)
    [21, 12, 21, 11] = ([11, 12, 21, 21], 88) := by native_decide

#assert_axioms CLRS.Chapter08.bucketSortByRankWithCost_correct
#assert_axioms CLRS.Chapter08.bucketSortByRankWithCost_work_le

example : CLRS.Chapter08.bucketSortByRankWithCost 3 (fun x => x / 10) id [21, 12, 11, 22] =
    ([11, 12, 21, 22], 42) := by decide

#assert_axioms CLRS.Chapter09.minMax?_correct
#assert_axioms CLRS.Chapter09.minMax?_isSome_iff
#assert_axioms CLRS.Chapter09.minMax?_comparisons_le

example : CLRS.Chapter09.minMax? [4, 1, 9, 2, 9] = some ⟨1, 9, 6⟩ := by decide

example : CLRS.Chapter09.minMax? [] = none := by decide

#assert_axioms CLRS.Chapter09.PositionSelect.select_correct
#assert_axioms CLRS.Chapter09.PositionSelect.select_comparisons_le
#assert_axioms CLRS.Chapter09.PositionSelect.expectedComparisons_linear

example : CLRS.Chapter09.PositionSelect.select varied 1 [9, 2, 4, 2, 1] = ⟨some 2, 14, 21⟩ ∧
    CLRS.Chapter09.PositionSelect.select first 1 [9, 2, 4, 2, 1] = ⟨some 2, 9, 13⟩ := by decide

#assert_axioms CLRS.Chapter09.MeasuredSelect.select_correct
#assert_axioms CLRS.Chapter09.MeasuredSelect.select_comparisons_le

example : CLRS.Chapter09.MeasuredSelect.select 17 (List.replicate 52 9) = ⟨some 9, 173⟩ ∧
    CLRS.Chapter09.MeasuredSelect.select 52 (List.range 52) = ⟨none, 243⟩ := by decide +kernel

end ExperimentCatalog.Sorting
