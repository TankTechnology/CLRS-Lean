import CLRSLean.FourthEdition.Chapter_06

open CLRS.Chapter06

private def xs := [1,8,5,4,7,3]
private def built := [8,7,5,4,1,3]

example : (arrayBuildMaxHeapWithCost xs).1 = built ∧
    (arrayBuildMaxHeapWithCost xs).2 ≤ 18 ∧ (arrayBuildMaxHeapWithCost []).2 = 0 := by
  rw [arrayBuildMaxHeapWithCost_result]
  exact ⟨by decide, CLRS.Chapter06.arrayBuildMaxHeapWithCost_cost_le_linear xs,
    Nat.eq_zero_of_le_zero (CLRS.Chapter06.arrayBuildMaxHeapWithCost_cost_le_linear [])⟩

example : let out := arrayHeapSortInPlaceLoop 2 built 6
          HeapSortLoopInvariant out 4 ∧ out.Perm built ∧ out.length = 6 ∧
            out.drop 4 = [7,8] := by
  have start : HeapSortLoopInvariant built 6 := by
    have h := HeapSortLoopInvariant.initial xs
    rw [show arrayBuildMaxHeap xs = built by decide] at h
    exact h
  obtain ⟨hi,hp,hl⟩ := CLRS.Chapter06.arrayHeapSortInPlaceLoop_exact_state_correct
    2 (by decide) start
  exact ⟨hi,hp,hl,by decide⟩

example : ¬ (6 : Nat) ≤ built.length - 1 := by decide

-- Extract one of two equal maxima without activating either sentinel.
example : ∃ rest, arrayHeapExtractMax? [9,9,8,91,92] 3 = some (9,rest,2) ∧
    ArrayMaxHeap rest 2 ∧ (9 :: rest.take 2).Perm [9,9,8] ∧ rest.drop 3 = [91,92] := by
  have hh : ArrayMaxHeap [9,9,8,91,92] 3 := by
    have h := (arrayBuildMaxHeap_correct [9,9,8]).1
    rw [show arrayBuildMaxHeap [9,9,8] = [9,9,8] by decide] at h
    exact h.append_tail (tail := [91,92])
  obtain ⟨rest,k,run,hk,heap,hp,tail,_⟩ :=
    CLRS.Chapter06.arrayHeapExtractMax?_active_correct hh (by decide)
  have : k = 2 := by omega
  subst k
  exact ⟨rest,run,heap,hp,tail⟩

example : arrayHeapExtractMax? [91,92] 0 = none := by decide

example : let out := [10,9,4,5,91,92]
          ∃ cost, arrayHeapInsertWithCost? [9,5,4,91,92] 3 10 = some ((out,4), cost) ∧
            ArrayMaxHeap out 4 ∧ out.drop 4 = [91,92] ∧ cost ≤ 3 := by
  have hh : ArrayMaxHeap [9,5,4,91,92] 3 := by
    have h := (arrayBuildMaxHeap_correct [9,5,4]).1
    rw [show arrayBuildMaxHeap [9,5,4] = [9,5,4] by decide] at h
    exact h.append_tail (tail := [91,92])
  have run : arrayHeapInsertWithCost? [9,5,4,91,92] 3 10 =
      some (([10,9,4,5,91,92],4),3) := by decide
  obtain ⟨_,_,_,heap,_,tail,cost⟩ :=
    CLRS.Chapter06.arrayHeapInsertWithCost?_state_correct_and_log_cost hh run
  exact ⟨3,run,heap,tail,cost⟩

example : arrayHeapInsertWithCost? [9,5,4,91,92] 6 10 = none := by decide

open CLRS.IndexedQueue

example (h : Heap 1 Nat) (t : Heap 5 Nat) :
    (h.change 0 (some 8)).2 = 1 ∧ (t.change 4 (some 1)).2 = 4 ∧
    (t.change 4 none).2 = 4 := by
  simp only [CLRS.IndexedQueue.Heap.change_work]
  decide +kernel
