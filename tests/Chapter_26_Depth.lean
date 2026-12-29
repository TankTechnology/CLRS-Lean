import CLRSLean.FourthEdition.Chapter_26

open CLRS.Chapter27

-- A two-by-two multiplication has eight scalar leaves. Fork charges
-- contribute differently to work and to critical-path length.
example :
    let A : CLRS.Chapter04.SqMat ℤ 1 := !![1, 2; 3, 4]
    let B : CLRS.Chapter04.SqMat ℤ 1 := !![5, 6; 7, 8]
    (pMatMul ℤ 1 A B).work = 22 ∧ (pMatMul ℤ 1 A B).span = 7 ∧
    (pMatMul ℤ 1 A B).span = (pMatMul ℤ 1 A 0).span := by
  dsimp only
  rw [CLRS.Chapter27.pMatMul_work_eq, CLRS.Chapter27.pMatMul_span_eq,
      CLRS.Chapter27.pMatMul_span_eq]
  native_decide

example (A B : CLRS.Chapter04.SqMat ℤ 0) : (pMatMul ℤ 0 A B).work = 1 := by
  rw [CLRS.Chapter27.pMatMul_work_eq]
  native_decide

-- Equal keys stay on the non-strict side of the split.
example : LowerBoundSpec [1,2,2,4] 2 1 ∧ LowerBoundSpec [1,2,2,4] 0 0 ∧
    LowerBoundSpec [1,2,2,4] 5 4 := by
  have h := fun p : ℕ => CLRS.Chapter27.binaryLowerBound_partition [1,2,2,4] p (by decide)
  have h₁ := h 2
  have h₂ := h 0
  have h₃ := h 5
  rw [show (binaryLowerBound [1,2,2,4] 2).value = 1 by native_decide] at h₁
  rw [show (binaryLowerBound [1,2,2,4] 0).value = 0 by native_decide] at h₂
  rw [show (binaryLowerBound [1,2,2,4] 5).value = 4 by native_decide] at h₃
  exact ⟨h₁, h₂, h₃⟩

-- The lower inequality applies even to already sorted and constant data.
example (xs : List ℕ) (h : xs ∈ [List.range 8, (List.range 8).reverse, List.replicate 8 1]) :
    32 ≤ 16 * ((pMergeSort xs).work + 8 + 1) := by
  have hlen : xs.length = 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp
  have hwork := CLRS.Chapter27.pMergeSort_work_lower xs
  rw [hlen, show Nat.log 2 8 = 3 by decide] at hwork
  exact hwork

example : 0 ≤ 16 * ((pMergeSort ([] : List ℕ)).work + 1) := by
  exact CLRS.Chapter27.pMergeSort_work_lower ([] : List ℕ)
