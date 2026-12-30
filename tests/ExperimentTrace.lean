import CLRSLean.Experiments.Trace
import CLRSLean.Audit.Axioms

open CLRS.Experiments
#assert_axioms recordDraws_erase
#assert_axioms heapLoop_erase
#assert_axioms selectLoop_erase
#assert_axioms lcsRows_erase
#assert_axioms heapSort_erase
#assert_axioms merges_erase
#assert_axioms selectLoop_tests

example : ((selectLoop 52 17 (List.replicate 52 9)).events.map Split.tests).sum = 173 := by
  rw [selectLoop_tests, selectLoop_erase]
  decide +kernel

example : (heapSort [4, 1, 2]).events = [[4, 1, 2], [2, 1, 4], [1, 2, 4]] := by decide
example : (merges [4, 1, 5, 2]).events = [[1, 4], [2, 5], [1, 2, 4, 5]] := by native_decide
example : (lcsRows [1, 2] [2, 1]).events = [[1, 1, 0], [1, 0, 0], [0, 0, 0]] := by decide
