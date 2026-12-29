import CLRSLean.FourthEdition.Chapter_26

open CLRS.Chapter27

-- An uneven split puts equal keys on opposite sides of the merge.
private def input : List Nat := [3, 1, 2, 1, 3, 2, 1]

example : (pMergeSort input).value = [1, 1, 1, 2, 2, 3, 3] := by native_decide

example :
    let run := pMergeSort input
    run.value.Pairwise (· ≤ ·) ∧ run.value.Perm input ∧
      run.work ≤ 3072 ∧ run.span ≤ 6912 := by
  have hs := pMergeSort_correct input
  exact ⟨hs.sorted, hs.perm, pMergeSort_work_upper input, pMergeSort_span_upper input⟩

example : (pMergeSort ([] : List Nat)).work ≤ 128 := pMergeSort_work_upper _
example : (pMergeSort [7]).span ≤ 256 := pMergeSort_span_upper _
