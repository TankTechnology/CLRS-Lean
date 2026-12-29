import CLRSLean.FourthEdition.Chapter_06

/-! # Boundary between active elements and the untouched backing list -/
open CLRS.Chapter06

private def input := [1, 8, 5, 4, 7, 3]

-- The faulty root descends through index 1 to index 4. The large suffix is inactive.
example : maxHeapifyFuel 6 (input ++ [91,92]) 6 0 = [8,7,5,4,1,3,91,92] := by decide
example (k : Nat) (h : 6 ≤ k) :
    valAt (maxHeapifyFuel 6 (input ++ [91,92]) 6 0) k = valAt (input ++ [91,92]) k :=
  maxHeapifyFuel_valAt_of_heapSize_le (by decide) (by decide) h

-- A six-element heap has an incomplete final level.
example : arrayBuildMaxHeap input = [8,7,5,4,1,3] := by decide
example : (arrayBuildMaxHeap input).Perm input := (arrayBuildMaxHeap_correct input).2.1
example : (arrayBuildMaxHeap input)[4]! ≤ (arrayBuildMaxHeap input)[0]! := by decide
example : (arrayHeapSortInPlaceWithCost input).1 = [1,3,4,5,7,8] := by native_decide
example : (arrayHeapSortInPlaceWithCost input).2 ≤ heapSortNLogNBound input.length :=
  (arrayHeapSortInPlaceWithCost_correct_and_log_cost input).2.2

example (a : List Nat) (n i : Nat) (ha : ArrayMaxHeap a n) (hi : i < n) :
    a[i]'(Nat.lt_of_lt_of_le hi ha.heapSize_le_length) ≤
      a[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hi) ha.heapSize_le_length) :=
  ha.getElem_le_root hi

-- The bound applies to an active index even when larger backing entries follow.
private theorem repaired : ArrayMaxHeap (maxHeapifyFuel 6 (input ++ [91,92]) 6 0) 6 := by
  apply ArrayMaxHeapFrom.to_global
  refine maxHeapifyFuel_repair_subtree ?_ (by decide) (by decide)
  refine ⟨by decide, ?_, ?_⟩
  · intro i _ hi hne hchild
    have hbound : i ≤ 2 := by unfold left at hchild; omega
    interval_cases i <;> first | contradiction | decide +revert
  · intro i _ hi hne hchild
    have hbound : i ≤ 1 := by unfold right at hchild; omega
    interval_cases i <;> first | contradiction | decide +revert

example : let a := maxHeapifyFuel 6 (input ++ [91,92]) 6 0
          a[4]! ≤ a[0]! ∧ a[0]! < a[6]! ∧ a[0]! < a[7]! :=
  ⟨repaired.getElem_le_root (i := 4) (by decide), by decide⟩

example : ArrayMaxHeap (arrayBuildMaxHeap input) 6 ∧
    (arrayBuildMaxHeap input).Perm input ∧ (arrayBuildMaxHeap input).length = 6 :=
  arrayBuildMaxHeap_correct input

example : (arrayHeapSortInPlaceWithCost input).2 ≤ 42 :=
  (arrayHeapSortInPlaceWithCost_correct_and_log_cost input).2.2

example : (arrayHeapSortInPlaceWithCost []).2 = 0 :=
  Nat.eq_zero_of_le_zero (arrayHeapSortInPlaceWithCost_correct_and_log_cost []).2.2
