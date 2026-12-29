import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_26

/-! # Chapter 26 flagship trust surface -/

#check CLRS.Chapter27.CompDAG.greedySchedule_time_le_work_div_add_span
#check CLRS.Chapter27.pMergeSort_correct
#check CLRS.Chapter27.strassenWork_allInput_bigTheta

#assert_axioms CLRS.Chapter27.CompDAG.greedySchedule_time_le_work_div_add_span
#assert_axioms CLRS.Chapter27.pMergeSort_correct
#assert_axioms CLRS.Chapter27.strassenWork_allInput_bigTheta
#assert_axioms CLRS.Chapter27.pMatMul_correct
#assert_axioms CLRS.Chapter27.pAddPadded_correct
#assert_axioms CLRS.Chapter27.pMatMulPadded_correct
#assert_axioms CLRS.Chapter27.pMatMulPadded_work_bigTheta
#assert_axioms CLRS.Chapter27.pMatMulPadded_span_bigTheta

example (R : Type*) [Ring R] (k : ℕ) (A B : CLRS.Chapter04.SqMat R k) :
    (CLRS.Chapter27.pMatMul R k A B).value = A * B :=
  CLRS.Chapter27.pMatMul_correct R k A B

example : (CLRS.Chapter27.pMergeSort [7]).value = [7] := by
  rw [CLRS.Chapter27.pMergeSort.eq_def]
  norm_num [CLRS.Chapter27.Costed.charge]

open CLRS.Chapter27

example {R : Type*} [Ring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (pAddPadded A B).value = A + B :=
  CLRS.Chapter27.pAddPadded_correct A B

example {R : Type*} [Ring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (pMatMulPadded A B).value = A * B :=
  CLRS.Chapter27.pMatMulPadded_correct A B

example {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) R) :
    let run := pMatMulPadded A B
    n ^ 3 ≤ run.work ∧ run.work ≤ 32 * n ^ 3 ∧
      run.span = (Nat.clog 2 n) ^ 2 + 5 * Nat.clog 2 n + 1 :=
  ⟨(pMatMulPadded_work_bounds A B hn).1, (pMatMulPadded_work_bounds A B hn).2,
    pMatMulPadded_span_eq A B⟩

-- The last row and column survive padding a 3 × 3 input to 4 × 4.
example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 4, 5, 6; 7, 8, 9]
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![3, 2, 1; 6, 5, 4; 9, 8, 7]
    let run := pMatMulPadded A B
    run.value 2 2 = 102 ∧ run.work = 214 ∧ run.span = 15 ∧
      (pAddPadded A B).value 2 2 = 16 := by
  decide +kernel

-- Empty matrices use a single padded scalar and yield an empty product.
example (A B : Matrix (Fin 0) (Fin 0) ℤ) :
    (pMatMulPadded A B).value = 0 ∧ (pMatMulPadded A B).work = 1 := by
  constructor
  · ext i
    exact Fin.elim0 i
  · rw [pMatMulPadded_work_eq]
    decide +kernel

universe u

-- §26.1 The basics of fork-join parallelism
example (G : CompDAG) (processors : ℕ) (hp : 0 < processors) :
    (G.greedySchedule processors hp).time ≤ G.work / processors + G.span :=
  CLRS.Chapter27.CompDAG.greedySchedule_time_le_work_div_add_span G processors hp

-- §26.3 Parallel merge sort
example {α : Type u} [LinearOrder α] (xs : List α) :
    PMergeSortSpec xs (pMergeSort xs).value :=
  CLRS.Chapter27.pMergeSort_correct xs

#assert_axioms CLRS.Chapter27.pMergeSort_work_upper
example {α : Type u} [LinearOrder α] (xs : List α) :
    (pMergeSort xs).work ≤ 128 * (xs.length + 1) * (Nat.log 2 xs.length + 1) :=
  CLRS.Chapter27.pMergeSort_work_upper xs

#assert_axioms CLRS.Chapter27.pMergeSort_span_upper
example {α : Type u} [LinearOrder α] (xs : List α) :
    (pMergeSort xs).span ≤ 256 * (Nat.log 2 xs.length + 1) ^ 3 :=
  CLRS.Chapter27.pMergeSort_span_upper xs

universe depthU1

-- §26.2
#assert_axioms CLRS.Chapter27.pMatMul_span_eq
example :
    ∀ (R : Type u) [Ring R] (k : ℕ) (A B : CLRS.Chapter04.SqMat R k),
      (CLRS.Chapter27.pMatMul R k A B).span = CLRS.Chapter27.pMatMulExecSpan (2 ^ k) :=
  CLRS.Chapter27.pMatMul_span_eq

-- §26.2
#assert_axioms CLRS.Chapter27.pMatMul_work_eq
example :
    ∀ (R : Type u) [Ring R] (k : ℕ) (A B : CLRS.Chapter04.SqMat R k),
      (CLRS.Chapter27.pMatMul R k A B).work = CLRS.Chapter27.pMatMulExecWork (2 ^ k) :=
  CLRS.Chapter27.pMatMul_work_eq

-- §26.3
#assert_axioms CLRS.Chapter27.binaryLowerBound_partition
example :
    ∀ {α : Type depthU1} [LinearOrder α] (xs : List α) (pivot : α),
      List.Pairwise (fun x1 x2 => x1 ≤ x2) xs →
        CLRS.Chapter27.LowerBoundSpec xs pivot (CLRS.Chapter27.binaryLowerBound xs pivot).value :=
  CLRS.Chapter27.binaryLowerBound_partition

-- §26.3
#assert_axioms CLRS.Chapter27.pMergeSort_work_lower
example :
    ∀ {α : Type depthU1} [LinearOrder α] (xs : List α),
      xs.length * (Nat.log 2 xs.length + 1) ≤ 16 * ((CLRS.Chapter27.pMergeSort xs).work + xs.length + 1) :=
  CLRS.Chapter27.pMergeSort_work_lower

-- §26.2
#assert_axioms CLRS.Chapter27.ParallelProduct.padded_spec
example :
    ∀ {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R),
      CLRS.Chapter27.ParallelProduct.padded A B =
        { value := A * B, work := CLRS.Chapter27.ParallelProduct.work (Nat.clog 2 n),
          span := CLRS.Chapter27.ParallelProduct.span (Nat.clog 2 n) } :=
  CLRS.Chapter27.ParallelProduct.padded_spec
