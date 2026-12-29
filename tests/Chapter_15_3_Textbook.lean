import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.HeapExecution
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.TextbookCost
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.TextbookLemmas
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.Complexity

open CLRS.HuffmanV2

#check textbookCost_eq_cost
#check lemma15_2_greedy_choice
#check lemma15_3_optimal_substructure
#check huffmanOfFreqsComparisons_le_quadratic
#check textbookHeapHuffmanWork_le_nlogn

#assert_axioms textbookCost_eq_cost
#assert_axioms lemma15_2_greedy_choice
#assert_axioms lemma15_3_optimal_substructure
#assert_axioms huffmanOfFreqsComparisons_le_quadratic

example :
    textbookCost
      (HuffTree.htInner (HuffTree.htLeaf 0 2) (HuffTree.htLeaf 1 3)) = 5 := by
  decide

-- Equal frequencies need no tie-breaking convention for the optimality test.
private def tied : List (Nat × Nat) := [(0,5), (1,5), (2,7)]
example : let tree := (heapHuffmanOfFreqsWithCost tied).value
    optimum tree ∧ freqOf 0 tree = 5 ∧ freqOf 1 tree = 5 ∧ freqOf 2 tree = 7 := by
  obtain ⟨_, freq, opt, _⟩ := heapHuffmanOfFreqs_correct tied
    (by decide) (by simp [tied]) (by decide)
  exact ⟨opt, freq 0, freq 1, freq 2⟩

example : (heapHuffmanOfFreqsWithCost tied).work ≤ 36 :=
  heapHuffmanOfFreqs_work_le_nlogn tied

-- The heap bound survives a failed symbol-uniqueness or nonempty premise.
private def repeated : List (Nat × Nat) := [(0,5), (0,7)]
example : ¬(repeated.map Prod.fst).Nodup ∧
    (heapHuffmanOfFreqsWithCost repeated).work ≤ 16 :=
  ⟨by decide, heapHuffmanOfFreqs_work_le_nlogn repeated⟩
example : (heapHuffmanOfFreqsWithCost []).work ≤ 0 :=
  heapHuffmanOfFreqs_work_le_nlogn []
