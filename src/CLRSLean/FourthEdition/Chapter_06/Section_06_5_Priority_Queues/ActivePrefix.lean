import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues

/-!
# Section 6.5 — The active keys of a priority queue

The first {lit}`heapSize` cells represent a multiset of live keys. Cells
past this boundary can hold arbitrary values, even values greater than the
maximum. Each operation below succeeds on valid inputs, preserves the old
inactive suffix in order, and changes the active multiset by exactly the
specified occurrence. Deletion via increase-key and extraction uses
cancellation of one maximum, so ties need no special case.
-/

namespace CLRS.Chapter06

private theorem take_perm_of_drop_eq {a b : List Nat} {n : Nat}
    (hp : a.Perm b) (ht : a.drop n = b.drop n) : (a.take n).Perm (b.take n) := by
  apply (List.perm_append_right_iff (b.drop n)).mp
  rw [List.take_append_drop, ← ht, List.take_append_drop]
  exact hp

private theorem swapAt_drop {a : List Nat} {n i j : Nat} (hi : i < n) (hj : j < n) :
    (swapAt a i j).drop n = a.drop n := by
  unfold swapAt
  split
  · rw [List.drop_set_of_lt hj, List.drop_set_of_lt hi]
  · rfl

private theorem bubbleUp_drop (fuel : Nat) (a : List Nat) {n i : Nat} (hi : i < n) :
    (arrayHeapIncreaseKeyBubbleUpFuel fuel a n i).drop n = a.drop n := by
  induction fuel generalizing a i with
  | zero => rfl
  | succ fuel ih =>
    rw [arrayHeapIncreaseKeyBubbleUpFuel]
    split_ifs with hpos
    · have hp := (parent_lt_self hpos).trans hi
      rw [ih _ hp, swapAt_drop hi hp]
    · rfl
    · rfl

/-- Increasing a live key modifies just this occurrence, up to reordering the heap. -/
theorem arrayHeapIncreaseKey?_active_correct {a : List Nat} {n i key : Nat}
    (ha : ArrayMaxHeap a n) (hi : i < n) (hk : valAt a i ≤ key) :
    ∃ rest, arrayHeapIncreaseKey? a n i key = some rest ∧
      ArrayMaxHeap rest n ∧
      (rest.take n).Perm ((a.take n).set i key) ∧
      rest.drop n = a.drop n := by
  let rest := arrayHeapIncreaseKeyBubbleUpFuel i (a.set i key) n i
  have hrun : arrayHeapIncreaseKey? a n i key = some rest := by
    rw [arrayHeapIncreaseKey?, dif_pos ⟨hi, ha.heapSize_le_length, hk⟩]
  obtain ⟨_, _, _, hheap, _, hperm⟩ := arrayHeapIncreaseKey?_state_correct ha hrun
  have htail := bubbleUp_drop i (a.set i key) hi
  refine ⟨rest, hrun, hheap, ?_, htail.trans (List.drop_set_of_lt hi)⟩
  simpa only [List.take_set] using take_perm_of_drop_eq hperm htail

/-- Heapifying the new root leaves every older inactive cell untouched. -/
private theorem extract_drop (a : List Nat) (k : Nat) (hlen : k < a.length) :
    (maxHeapifyFuel k (swapAt a 0 k) k 0).drop (k + 1) = a.drop (k + 1) := by
  refine Eq.trans ?_ (swapAt_drop (a := a) (i := 0) (j := k) (n := k + 1)
    (Nat.succ_pos _) (Nat.lt_succ_self k))
  cases k with
  | zero => rfl
  | succ k =>
    have hbound : k + 1 ≤ (swapAt a 0 (k + 1)).length := by
      rw [swapAt_length]
      exact hlen.le
    apply List.ext_getElem
    · simp only [List.length_drop, maxHeapifyFuel_length]
    intro i hl hr
    rw [List.getElem_drop, List.getElem_drop, ← valAt_eq_getElem, ← valAt_eq_getElem]
    exact maxHeapifyFuel_valAt_of_heapSize_le hbound (Nat.succ_pos _) (by omega)

/-- Extraction removes one copy of the old maximum and stores it in the newly
inactive cell. The suffix that was already inactive is preserved. -/
theorem arrayHeapExtractMax?_active_correct {a : List Nat} {n : Nat}
    (ha : ArrayMaxHeap a n) (hn : 0 < n) :
    ∃ rest k, arrayHeapExtractMax? a n = some (valAt a 0, rest, k) ∧
      k + 1 = n ∧ ArrayMaxHeap rest k ∧
      (valAt a 0 :: rest.take k).Perm (a.take n) ∧
      rest.drop n = a.drop n ∧ valAt rest k = valAt a 0 := by
  cases n with
  | zero => omega
  | succ k =>
    have hlen := ha.heapSize_le_length
    let rest := maxHeapifyFuel k (swapAt a 0 k) k 0
    have hrun : arrayHeapExtractMax? a (k + 1) = some (valAt a 0, rest, k) := by
      rw [arrayHeapExtractMax?, dif_pos ⟨hn, hlen⟩, valAt_eq_getElem a (hn.trans_le hlen)]
      rfl
    obtain ⟨_, _, hheap, _, hperm, _, hcell, hstored⟩ :=
      arrayHeapExtractMax?_state_correct ha hrun
    have htail : rest.drop (k + 1) = a.drop (k + 1) := extract_drop a k hlen
    refine ⟨rest, k, hrun, rfl, hheap, ?_, htail, hstored⟩
    have hb := take_perm_of_drop_eq hperm htail
    rw [List.take_add_one, List.getElem?_eq_getElem hcell, ← valAt_eq_getElem, hstored] at hb
    exact (List.perm_append_comm (l₁ := [valAt a 0]) (l₂ := rest.take k)).trans hb

private theorem le_root_of_mem_take {a : List Nat} {n x : Nat}
    (ha : ArrayMaxHeap a n) (hx : x ∈ a.take n) : x ≤ valAt a 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hx
  rw [← valAt_eq_getElem]
  exact ha.valAt_le_root (by omega)

/-- Deleting an in-range cell removes its key once, including when that key
is duplicated or tied for the maximum. No inactive key enters the heap. -/
theorem arrayHeapDelete?_active_correct {a : List Nat} {n i : Nat}
    (ha : ArrayMaxHeap a n) (hi : i < n) :
    ∃ rest k, arrayHeapDelete? a n i = some (valAt a i, rest, k) ∧
      k + 1 = n ∧ ArrayMaxHeap rest k ∧
      (valAt a i :: rest.take k).Perm (a.take n) ∧
      rest.drop n = a.drop n := by
  have hlen := ha.heapSize_le_length
  have hi' : i < (a.take n).length := by simpa [List.length_take_of_le hlen] using hi
  obtain ⟨raised, hraise, hr, hbag, htail⟩ :=
    arrayHeapIncreaseKey?_active_correct ha hi (ha.valAt_le_root hi)
  have hn := Nat.zero_lt_of_lt hi
  obtain ⟨rest, k, hextract, hk, hrest, hrem, hsuffix, _⟩ :=
    arrayHeapExtractMax?_active_correct hr hn
  have heq : valAt raised 0 = valAt a 0 := by
    apply Nat.le_antisymm
    · have hm := (hrem.trans hbag).mem_iff.mp List.mem_cons_self
      rcases List.mem_or_eq_of_mem_set hm with hm | hm
      · exact le_root_of_mem_take ha hm
      · exact hm.le
    · exact le_root_of_mem_take hr (hbag.mem_iff.mpr (List.mem_set hi' _))
  refine ⟨rest, k, ?_, hk, hrest, ?_, hsuffix.trans htail⟩
  · simp [arrayHeapDelete?, hi, hlen, hraise, hextract]
  · rw [heq] at hrem
    have hcell : (a.take n)[i]? = some (valAt a i) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (hi.trans_le hlen),
        valAt_eq_getElem]
    apply (List.perm_cons (valAt a 0)).mp
    exact (List.Perm.swap _ _ _).trans ((List.Perm.cons (valAt a i)
      (hrem.trans hbag)).trans (cons_set_perm_of_get? hcell))

end CLRS.Chapter06
