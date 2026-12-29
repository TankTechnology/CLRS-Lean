import CLRSLean.FourthEdition.Chapter_06

/-! # Priority-queue active keys and inactive suffix regressions -/

open CLRS.Chapter06

example {a : List Nat} {n i key : Nat}
    (ha : ArrayMaxHeap a n) (hi : i < n) (hk : valAt a i ≤ key) :
    ∃ b, arrayHeapIncreaseKey? a n i key = some b ∧
      ArrayMaxHeap b n ∧ (b.take n).Perm ((a.take n).set i key) ∧ b.drop n = a.drop n :=
  arrayHeapIncreaseKey?_active_correct ha hi hk

example {a : List Nat} {n : Nat} (ha : ArrayMaxHeap a n) (hn : 0 < n) :
    ∃ b k, arrayHeapExtractMax? a n = some (valAt a 0, b, k) ∧
      k + 1 = n ∧ ArrayMaxHeap b k ∧
      (valAt a 0 :: b.take k).Perm (a.take n) ∧
      b.drop n = a.drop n ∧ valAt b k = valAt a 0 :=
  arrayHeapExtractMax?_active_correct ha hn

-- The old backing-list permutation alone allowed 8 to escape the live heap.
example : arrayHeapDelete? [9,4,8] 3 1 = some (4, [9,8,9], 2) := by decide

example : ([9,9,8] : List Nat).Perm ([9,4,8].set 1 9) ∧
    ¬ (4 :: ([9,9,8] : List Nat).take 2).Perm [9,4,8] := by decide

-- The two trailing keys are inactive even though 90 exceeds the old maximum.
example : arrayHeapDelete? [9,9,8,90,12] 3 1 = some (9,[9,8,9,90,12],2) := by decide
example : arrayHeapIncreaseKey? [9,4,8,90,12] 3 1 10 = some [10,9,8,90,12] := by decide
example : arrayHeapExtractMax? [9,4,8,90,12] 3 = some (9,[8,4,9,90,12],2) := by decide
example : arrayHeapDelete? [4,99] 1 0 = some (4,[4,99],0) := by decide
example : arrayHeapDelete? [4,99] 1 1 = none := by decide
example : arrayHeapExtractMax? [4] 0 = none := by decide
example : arrayHeapIncreaseKey? [4] 1 0 3 = none := by decide

example {a : List Nat} {n i : Nat} (ha : ArrayMaxHeap a n) (hi : i < n) :
    ∃ rest k, arrayHeapDelete? a n i = some (valAt a i, rest, k) ∧
      k + 1 = n ∧ ArrayMaxHeap rest k ∧
      (valAt a i :: rest.take k).Perm (a.take n) ∧ rest.drop n = a.drop n :=
  arrayHeapDelete?_active_correct ha hi
