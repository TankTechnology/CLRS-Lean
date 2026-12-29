import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_06

/-! # Chapter 6 flagship trust surface -/

#check CLRS.Chapter06.arrayHeapSortInPlaceWithCost_correct_and_log_cost
#check CLRS.Chapter06.buildMaxHeapLinearBound_isBigO_n
#check CLRS.Chapter06.arrayHeapIncreaseKey?_state_correct
#check CLRS.Chapter06.arrayHeapInsert_state_correct
#check CLRS.Chapter06.arrayHeapInsert?_state_correct
#check CLRS.Chapter06.arrayHeapInsertWithCost?_state_correct_and_log_cost
#check CLRS.Chapter06.arrayHeapDelete?_state_correct

#assert_axioms CLRS.Chapter06.arrayHeapSortInPlaceWithCost_correct_and_log_cost
#assert_axioms CLRS.Chapter06.buildMaxHeapLinearBound_isBigO_n

/-- Package the advertised array-level priority-queue updates into one
audit declaration, keeping the chapter-wide flagship budget at three. -/
private def IncreaseKeyStateContract : Prop :=
  ∀ {a rest : List Nat} {heapSize i key : Nat},
    CLRS.Chapter06.ArrayMaxHeap a heapSize →
    CLRS.Chapter06.arrayHeapIncreaseKey? a heapSize i key = some rest →
      i < heapSize ∧
        heapSize ≤ a.length ∧
        CLRS.Chapter06.valAt a i ≤ key ∧
        CLRS.Chapter06.ArrayMaxHeap rest heapSize ∧
        rest.length = a.length ∧
        rest.Perm (a.set i key)

private def DeleteStateContract : Prop :=
  ∀ {a rest : List Nat} {heapSize i deleted newHeapSize : Nat},
    CLRS.Chapter06.ArrayMaxHeap a heapSize →
    CLRS.Chapter06.arrayHeapDelete? a heapSize i =
        some (deleted, rest, newHeapSize) →
      i < heapSize ∧
        heapSize ≤ a.length ∧
        deleted = CLRS.Chapter06.valAt a i ∧
        newHeapSize + 1 = heapSize ∧
        CLRS.Chapter06.ArrayMaxHeap rest newHeapSize ∧
        rest.length = a.length ∧
        rest.Perm (a.set i (CLRS.Chapter06.valAt a 0)) ∧
        ∀ {k : Nat}, k < heapSize →
          CLRS.Chapter06.valAt a k ≤ CLRS.Chapter06.valAt a 0

private def InsertStateContract : Prop :=
  ∀ {a : List Nat} (key : Nat),
    CLRS.Chapter06.ArrayMaxHeap a a.length →
      CLRS.Chapter06.ArrayMaxHeap
          (CLRS.Chapter06.arrayHeapInsert a key) (a.length + 1) ∧
        (CLRS.Chapter06.arrayHeapInsert a key).length = a.length + 1 ∧
        (CLRS.Chapter06.arrayHeapInsert a key).Perm (key :: a)

private def CheckedInsertCostContract : Prop :=
  ∀ {a rest : List Nat} {heapSize newHeapSize key cost : Nat},
    CLRS.Chapter06.ArrayMaxHeap a heapSize →
    CLRS.Chapter06.arrayHeapInsertWithCost? a heapSize key =
        some ((rest, newHeapSize), cost) →
      heapSize ≤ a.length ∧
        newHeapSize = heapSize + 1 ∧
        rest.length = a.length + 1 ∧
        CLRS.Chapter06.ArrayMaxHeap rest newHeapSize ∧
        rest.Perm (key :: a) ∧
        rest.drop newHeapSize = a.drop heapSize ∧
        cost ≤ Nat.log 2 newHeapSize + 1

private theorem priorityQueue_state_bundle :
    IncreaseKeyStateContract ∧ InsertStateContract ∧
      CheckedInsertCostContract ∧ DeleteStateContract :=
  ⟨CLRS.Chapter06.arrayHeapIncreaseKey?_state_correct,
    CLRS.Chapter06.arrayHeapInsert_state_correct,
    CLRS.Chapter06.arrayHeapInsertWithCost?_state_correct_and_log_cost,
    CLRS.Chapter06.arrayHeapDelete?_state_correct⟩

#assert_axioms priorityQueue_state_bundle

#assert_axioms CLRS.Chapter06.arrayHeapIncreaseKey?_active_correct
#assert_axioms CLRS.Chapter06.arrayHeapExtractMax?_active_correct
#assert_axioms CLRS.Chapter06.arrayHeapDelete?_active_correct

example {a : List Nat} {n i : Nat} (ha : CLRS.Chapter06.ArrayMaxHeap a n) (hi : i < n) :
    ∃ rest k, CLRS.Chapter06.arrayHeapDelete? a n i =
        some (CLRS.Chapter06.valAt a i, rest, k) ∧
      k + 1 = n ∧ CLRS.Chapter06.ArrayMaxHeap rest k ∧
      (CLRS.Chapter06.valAt a i :: rest.take k).Perm (a.take n) ∧
      rest.drop n = a.drop n :=
  CLRS.Chapter06.arrayHeapDelete?_active_correct ha hi

example : CLRS.Chapter06.arrayHeapSortInPlace [4, 1, 3, 2] = [1, 2, 3, 4] := by
  decide

#assert_axioms CLRS.IndexedQueue.Heap.Represents.minimum
#assert_axioms CLRS.IndexedQueue.Heap.Represents.no_live
#assert_axioms CLRS.IndexedQueue.Heap.Represents.sync
#assert_axioms CLRS.IndexedQueue.Heap.build_rep
#assert_axioms CLRS.IndexedQueue.Heap.change_work
#assert_axioms CLRS.IndexedQueue.Heap.sync_work

-- §6.1 Heaps
#assert_axioms CLRS.Chapter06.ArrayMaxHeap.getElem_le_root
open CLRS.Chapter06 in
example {a : List ℕ} {heapSize : ℕ} (h : ArrayMaxHeap a heapSize) {i : ℕ}
    (hi : i < heapSize) :
    a[i]'(Nat.lt_of_lt_of_le hi h.heapSize_le_length) ≤
      a[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hi) h.heapSize_le_length) :=
  CLRS.Chapter06.ArrayMaxHeap.getElem_le_root h hi

-- §6.2 Maintaining the heap property
#assert_axioms CLRS.Chapter06.maxHeapifyFuel_repair_subtree
open CLRS.Chapter06 in
example {fuel : ℕ} {a : List ℕ} {heapSize i : ℕ} :
    ArrayMaxHeapExceptFrom a heapSize i i →
      i < heapSize →
        heapSize - i ≤ fuel →
          ArrayMaxHeapFrom (maxHeapifyFuel fuel a heapSize i)
            heapSize i :=
  CLRS.Chapter06.maxHeapifyFuel_repair_subtree

-- §6.3 Building a heap
#assert_axioms CLRS.Chapter06.arrayBuildMaxHeap_correct
open CLRS.Chapter06 in
example (xs : List ℕ) :
    ArrayMaxHeap (arrayBuildMaxHeap xs)
        (arrayBuildMaxHeap xs).length ∧
      (arrayBuildMaxHeap xs).Perm xs ∧
        (arrayBuildMaxHeap xs).length = xs.length :=
  CLRS.Chapter06.arrayBuildMaxHeap_correct xs

-- §6.4 The heapsort algorithm
open CLRS.Chapter06 in
example (xs : List ℕ) :
    OrderedAsc (arrayHeapSortInPlaceWithCost xs).1 ∧
      (arrayHeapSortInPlaceWithCost xs).1.Perm xs ∧
        (arrayHeapSortInPlaceWithCost xs).2 ≤
          heapSortNLogNBound xs.length :=
  CLRS.Chapter06.arrayHeapSortInPlaceWithCost_correct_and_log_cost xs

-- §6.4
#assert_axioms CLRS.Chapter06.arrayBuildMaxHeapWithCost_cost_le_linear
example :
    ∀ (xs : List ℕ),
      (CLRS.Chapter06.arrayBuildMaxHeapWithCost xs).2 ≤ CLRS.Chapter06.buildMaxHeapLinearBound xs.length :=
  CLRS.Chapter06.arrayBuildMaxHeapWithCost_cost_le_linear

-- §6.4
#assert_axioms CLRS.Chapter06.arrayHeapSortInPlaceLoop_exact_state_correct
example :
    ∀ (fuel : ℕ) {a : List ℕ} {heapSize : ℕ},
      fuel ≤ heapSize - 1 →
        CLRS.Chapter06.HeapSortLoopInvariant a heapSize →
          CLRS.Chapter06.HeapSortLoopInvariant (CLRS.Chapter06.arrayHeapSortInPlaceLoop fuel a heapSize)
              (heapSize - fuel) ∧
            (CLRS.Chapter06.arrayHeapSortInPlaceLoop fuel a heapSize).Perm a ∧
              (CLRS.Chapter06.arrayHeapSortInPlaceLoop fuel a heapSize).length = a.length :=
  CLRS.Chapter06.arrayHeapSortInPlaceLoop_exact_state_correct

-- §6.5
example :
    ∀ {a : List ℕ} {n : ℕ},
      CLRS.Chapter06.ArrayMaxHeap a n →
        0 < n →
          ∃ rest k,
            CLRS.Chapter06.arrayHeapExtractMax? a n = Option.some (CLRS.Chapter06.valAt a 0, rest, k) ∧
              k + 1 = n ∧
                CLRS.Chapter06.ArrayMaxHeap rest k ∧
                  (CLRS.Chapter06.valAt a 0 :: List.take k rest).Perm (List.take n a) ∧
                    List.drop n rest = List.drop n a ∧ CLRS.Chapter06.valAt rest k = CLRS.Chapter06.valAt a 0 :=
  CLRS.Chapter06.arrayHeapExtractMax?_active_correct

-- §6.5
#assert_axioms CLRS.Chapter06.arrayHeapInsertWithCost?_state_correct_and_log_cost
example :
    ∀ {a rest : List ℕ} {heapSize newHeapSize key cost : ℕ},
      CLRS.Chapter06.ArrayMaxHeap a heapSize →
        CLRS.Chapter06.arrayHeapInsertWithCost? a heapSize key = Option.some ((rest, newHeapSize), cost) →
          heapSize ≤ a.length ∧
            newHeapSize = heapSize + 1 ∧
              rest.length = a.length + 1 ∧
                CLRS.Chapter06.ArrayMaxHeap rest newHeapSize ∧
                  rest.Perm (key :: a) ∧
                    List.drop newHeapSize rest = List.drop heapSize a ∧ cost ≤ Nat.log 2 newHeapSize + 1 :=
  CLRS.Chapter06.arrayHeapInsertWithCost?_state_correct_and_log_cost

-- §6.5
example :
    ∀ {n : ℕ} {K : Type} [LinearOrder K] (t : CLRS.IndexedQueue.Heap n K) (i : Fin n) (k : Option K),
      (t.change i k).2 = Nat.clog 2 n + 1 :=
  CLRS.IndexedQueue.Heap.change_work

-- §6.5
#assert_axioms CLRS.Chapter06.QueueTrace.run_correct
example :
    ∀ {s : CLRS.Chapter06.QueueTrace.State},
      s.Valid →
        ∀ (cs : List CLRS.Chapter06.QueueTrace.Command),
          have r := CLRS.Chapter06.QueueTrace.run s cs;
          CLRS.Chapter06.QueueTrace.Matches s cs r.steps r.finalState ∧
            r.finalState.Valid ∧ r.upFrames + r.downFrames ≤ CLRS.Chapter06.QueueTrace.allowance s cs :=
  CLRS.Chapter06.QueueTrace.run_correct
