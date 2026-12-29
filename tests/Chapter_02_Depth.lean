import CLRSLean.FourthEdition.Chapter_02

open CLRS.Chapter02

-- Odd lengths and repeated keys exercise both halves of the counted recursion.
example : let xs := [4,1,4,0,2]
          let result := mergeSortWithCost xs
          result.value = [0,1,2,4,4] ∧ result.value.SortedLE ∧
            result.value.Perm xs ∧ result.work = 17 := by
  obtain ⟨hs, hp⟩ := CLRS.Chapter02.mergeSortWithCost_correct [4,1,4,0,2]
  exact ⟨by native_decide, hs, hp, by native_decide⟩

example : (mergeSortWithCost []).work = 0 := by decide +kernel

example (xs : Nat → List Nat) (size : ∀ n, (xs n).length = n) :
    CLRS.Chapter03.isBigTheta (fun n => ((mergeSortWithCost (xs n)).work : ℝ))
      (fun n : Nat => (n : ℝ) * Real.log n) := by
  simp_rw [mergeSortWithCost_work_eq_length, size]
  exact CLRS.Chapter02.mergeSortWork_isBigTheta_nlogn

example : (merge [1,3] [1,2,3]).SortedLE ∧
    merge [1,3] [1,2,3] = [1,1,2,3,3] ∧
    (mergeWithCost [1,3] [1,2,3]).outputWrites = 5 := by
  have h := CLRS.Chapter02.merge_correct (left := [1,3]) (right := [1,2,3])
    (by decide) (by decide)
  exact ⟨h.1, by decide +kernel, h.2.2.2⟩

example : (mergeWithCost [] [1,1,3]).outputWrites = 3 ∧
    (mergeWithCost [] [1,1,3]).comparisons = 0 :=
  ⟨(CLRS.Chapter02.merge_correct (left := []) (right := [1,1,3])
    (by decide) (by decide)).2.2.2, by decide +kernel⟩
