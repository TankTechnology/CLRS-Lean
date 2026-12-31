import CLRSLean.FourthEdition
import Lean

/-! Boundary cases for individually reviewed family statements.
The tests use fourth-edition section numbers even when a namespace predates migration.
-/

namespace FamilyReview

-- 3.3. The identities also hold at a zero divisor in Lean's real number system.
example (x : ℝ) (b : Nat) :
    ⌈⌈x / ↑(0 : Nat)⌉ / (↑b : ℝ)⌉ = ⌈x / (↑(0 : Nat) * (↑b : ℝ))⌉ ∧
    ⌊⌊x / ↑b⌋ / (↑(0 : Nat) : ℝ)⌋ = ⌊x / ((↑b : ℝ) * ↑(0 : Nat))⌋ :=
  ⟨CLRS.Chapter03.ceil_nested_div_real x 0 b, CLRS.Chapter03.floor_nested_div_real x b 0⟩

open CLRS.Chapter05.OnlineHiring in
-- 5.4. There are no interviews left after the cutoff.
example : hiringStrategy 1 (Equiv.refl (Fin 1)) = none := by
  apply CLRS.Chapter05.OnlineHiring.hiringStrategy_none_iff.mpr
  intro j h
  omega

open CLRS.Chapter06 in
-- 6.4. Keep both copies of the repeated maximum within the control allowance.
example :
    let run := arrayHeapSortInPlaceWithCost [2, 1, 2]
    OrderedAsc run.1 ∧ run.1.Perm [2, 1, 2] ∧ run.2 ≤ heapSortControlBound 3 :=
  CLRS.Chapter06.arrayHeapSortInPlaceWithCost_correct_and_cost [2, 1, 2]

open CLRS.Chapter06 in
-- 6.4. Truncated subtraction leaves the correct residual prefix in both base cases.
example : HeapSortLoopInvariant (arrayHeapSortInPlace []) 0 ∧
    HeapSortLoopInvariant (arrayHeapSortInPlace [3]) 1 :=
  ⟨(CLRS.Chapter06.arrayHeapSortInPlace_exact_state_correct []).1,
   (CLRS.Chapter06.arrayHeapSortInPlace_exact_state_correct [3]).1⟩

open CLRS.Chapter06 in
-- 6.5. A full array still permits insertion. An oversized active range does not.
example : arrayHeapInsert? [9] 1 7 ≠ none ∧ arrayHeapInsert? [9] 2 7 = none := by
  rw [ne_eq, CLRS.Chapter06.arrayHeapInsert?_eq_none_iff,
      CLRS.Chapter06.arrayHeapInsert?_eq_none_iff]
  decide

open CLRS.Chapter06 in
-- 6.5. The physical array retains a copy of the root beyond the shortened active range.
example : arrayHeapDelete? [9, 5, 4, 91] 3 1 = some (5, [9, 4, 9, 91], 2) ∧
    ArrayMaxHeap [9, 4, 9, 91] 2 ∧ [9, 4, 9, 91].Perm [9, 9, 4, 91] := by
  have heap : ArrayMaxHeap [9, 5, 4, 91] 3 := by
    have h := (arrayBuildMaxHeap_correct [9, 5, 4]).1
    rw [show arrayBuildMaxHeap [9, 5, 4] = [9, 5, 4] by decide] at h
    exact h.append_tail (tail := [91])
  have out : arrayHeapDelete? [9, 5, 4, 91] 3 1 = some (5, [9, 4, 9, 91], 2) :=
    by decide +kernel
  obtain ⟨_, _, _, _, h, _, perm, _⟩ := CLRS.Chapter06.arrayHeapDelete?_state_correct heap out
  exact ⟨out, h, perm⟩

open CLRS.Chapter07 in
-- 7.1. A duplicate pivot belongs to the weak side. Keep the swap witness.
example :
    let r := clrsPartitionArray 2 [2, 1, 3]
    r.pivotIndex = 2 ∧ r.out[r.pivotIndex]? = some 2 ∧
      AllGt 2 (r.out.drop (r.pivotIndex + 1)) ∧ AdjacentSwapTrace [2, 2, 1, 3] r.out := by
  have h := CLRS.Chapter07.clrsPartitionArray_correct_with_trace 2 [2, 1, 3]
  exact ⟨by decide +kernel, h.2.1, h.2.2.2⟩

open CLRS.Chapter07 in
-- 7.4. A singleton incurs zero pair comparisons.
example : expectedRunningTime 1 = 0 := by
  rw [CLRS.Chapter07.expectedRunningTime_eq_sum_compared_prob]
  simp

open CLRS.Chapter08 in
-- 8.2. Even with a repeated largest key the controller includes both table visits.
example : (CountingExecution.execute 2 id [2, 0, 2]).controllerVisits = 12 := by
  apply CLRS.Chapter08.MutableOutput.countingSortArray_execution_cost 2 id [2, 0, 2]
  simp [AllKeysLe]

open CLRS.Chapter08 in
-- 8.3. The indexed pass bound counts repeated digit positions separately.
example : (radixSortByWithIndexedWork 1 [id, id] [0, 1, 0]).2 ≤ 60 := by
  apply CLRS.Chapter08.radixSortByWithIndexedWork_cost_le 1 [id, id] [0, 1, 0]
  simp [AllDigitsLe, AllKeysLe]

open CLRS.Chapter09 in
-- 9.3. A final incomplete group, repeated values, and the last valid rank.
example : ∃ x, medianOfMediansSelect? 5 [3, 1, 4, 1, 5, 9] = some x ∧
    RankCertificate [3, 1, 4, 1, 5, 9] 5 x := by
  obtain ⟨x, hx⟩ := CLRS.Chapter09.medianOfMediansSelect?_isSome_of_lt
    (k := 5) (xs := [3, 1, 4, 1, 5, 9]) (by decide)
  exact ⟨x, hx, CLRS.Chapter09.medianOfMediansSelect?_correct hx⟩

open CLRS.Chapter09 in
-- 9.3. Four trailing high values exercise the incomplete-group allowance.
example : let xs := [1, 2, 3, 4, 5, 6, 7, 8, 9]
    10 * ltCount 3 xs ≤ 75 ∧ 10 * gtCount 3 xs ≤ 75 := by
  have sorted : sortedCopy [1, 2, 3, 4, 5] = [1, 2, 3, 4, 5] := by
    exact List.mergeSort_eq_self (· ≤ ·) (by decide)
  exact CLRS.Chapter09.fullGroupsOfFive_medianPivot_partition_size_bound
    (xs := [1, 2, 3, 4, 5, 6, 7, 8, 9]) (medians := [3]) (pivot := 3)
    (by simp [fullGroupsOfFive, fullGroupsOfFiveFuel, medianOfFiveGroups?, medianOfFive?,
              selectByRank?, sorted]) (by decide +kernel)

open CLRS.Chapter11 in
-- 11.2. Both copies disappear from search in a bucket with another key.
example : ¬hashSearch (fun _ => 0) (hashDelete (fun _ => 0) 3 (fun _ => [3, 4, 3])) 3 := by
  rw [CLRS.Chapter11.hashSearch_hashDelete_iff]
  simp

open CLRS.Chapter11 in
-- 11.4. Repeated probes need no permutation hypothesis when every slot lacks the key.
example : openSearch (fun _ : Nat => some 2) [0, 0] 1 = false :=
  CLRS.Chapter11.openSearch_eq_false_of_absent _ _ _ (by simp)

open CLRS.Chapter13.RBTree in
-- 13.3 and 13.4. A zero logarithm leaves the terminal access allowance intact.
example : insertCost 4 empty ≤ 1 ∧ deleteCost 4 empty ≤ 1 := by
  constructor
  · simpa [size] using CLRS.Chapter13.RBTree.insertCost_log_bound 4 empty redBlackShape_empty
  · simpa [size] using CLRS.Chapter13.RBTree.deleteCost_log_bound 4 empty redBlackShape_empty

open CLRS.Chapter15 in
-- 14.2. Computing a singleton interval has an optimal multiplication count of zero.
example : (DPExecution.get (MatrixChainExecution.execute (fun _ => 7) 3).rows 0 3).cost = 0 := by
  have h := CLRS.Chapter15.MatrixChainExecution.execute_cost (fun _ => 7) 3 3 3 le_rfl le_rfl
  simpa [matrixChainOpt] using h

open CLRS.Chapter15.LCSTabulation in
-- 14.4. The empty axis still has boundary cells.
example : (execute [] [1, 2]).cells = 3 ∧ (execute [1, 2] []).cells = 3 :=
  ⟨CLRS.Chapter15.LCSTabulation.execute_cells [] [1, 2],
   CLRS.Chapter15.LCSTabulation.execute_cells [1, 2] []⟩

open CLRS.Chapter15 in
-- 14.4. An infeasible sequence can meet the length-only conclusion.
example : ¬IsCommonSubsequence [1] [1] [2] ∧
    ∀ zs, IsCommonSubsequence [1] [1] zs → zs.length ≤ [2].length := by
  constructor
  · intro h
    have : 2 ∈ [1] := h.1.subset (by simp)
    simp at this
  · apply CLRS.Chapter15.lcsTable_reconstruction_optimal lcsTable_certificate
    simp [lcsLength]

open CLRS.Chapter17 in
-- 16.1. This constant charge is compared with actual flips in FamilyReviewAggregate.
example : prefixCost bitFlipsForIncrement 8 ≤ 16 :=
  CLRS.Chapter17.binaryCounter_totalFlips_le 8

open CLRS.Chapter17 in
-- 16.4. Spare storage does not turn an empty removal into a charged operation.
example : dynamicTableDeleteCost ⟨0, 8⟩ = 0 :=
  CLRS.Chapter17.dynamicTableDeleteCost_empty _ rfl

open CLRS.Chapter17 in
-- 16.4. At quarter occupancy after deletion, a positive charge accompanies halving.
example : 0 < dynamicTableDeleteCost ⟨3, 8⟩ ∧ (dynamicTableDelete ⟨3, 8⟩).size = 4 :=
  ⟨(CLRS.Chapter17.dynamicTableDeleteCost_pos_iff_nonempty _).mpr (by decide),
   CLRS.Chapter17.dynamicTableDelete_size_of_contract ⟨3, 8⟩ (by decide)⟩

open CLRS.Chapter18 CLRS.Chapter18.BTree in
-- 18.1 and 18.3. Delete the only key at minimum degree, checking the stated cost model too.
example : let t := node [4] []
    ¬mem 4 (composedDeleteRoot 2 4 t) ∧ deleteCost 2 4 t ≤ diskAccessBound 2 t.totalKeys := by
  have hw : WellFormed 2 (node [4] []) := by
    simp [WellFormed, Sorted, ChildBounded, Occupancy]
    exact .leaf _
  have hu : WellFormedUnique 2 (node [4] []) := ⟨hw, by simp [UniqueKeys, keysOf]⟩
  have h := CLRS.Chapter18.BTree.composedDeleteRoot_mem_iff 2 4 4 le_rfl hu
  exact ⟨fun hm => (h.mp hm).1 rfl, CLRS.Chapter18.BTree.deleteCost_le_diskAccessBound 2 le_rfl hw 4⟩

open CLRS.Chapter24 CLRS.Chapter24.JohnsonExecution in
-- 23.3. The stored execution has a cubic allowance even when an edge is negative.
example : (johnsonStored (⟨{(0, 1)}, fun _ _ => -3⟩ : WeightedGraph (Fin 2))).work ≤ 432 :=
  CLRS.Chapter24.JohnsonExecution.johnsonStored_work_le _

open CLRS.Chapter27 in
-- 26.1. Empty and singleton loops have different base spans.
example : (parallelLoopTree 0 7).span = 0 ∧ (parallelLoopTree 1 7).span = 7 := by
  rw [CLRS.Chapter27.parallelLoop_span, CLRS.Chapter27.parallelLoop_span]
  decide

open CLRS.Chapter30 in
-- 30.1. No coefficient means no charged multiplication or addition.
example : (hornerEvalExec (n := 0) (fun _ => 1) 5).work = 0 :=
  CLRS.Chapter30.hornerEvalWork_exact _ _

open CLRS.Chapter32 in
-- 32.2. All characters collide under this encoding. Direct matching still filters shifts.
example : rabinKarpMatcher [1, 2, 1] [1] 2 1 (fun _ => 0) = [0, 2] := by
  rw [CLRS.Chapter32.rabinKarp_correct]
  decide +kernel

open CLRS.Chapter32 in
-- 32.5. The array indexes nonempty suffixes only.
example : 2 ∉ suffixArraySearch [4, 4] [] := by
  rw [CLRS.Chapter32.suffixArraySearch_mem_iff]
  simp

end FamilyReview
