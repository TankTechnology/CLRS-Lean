import CLRSLean.FourthEdition.Chapter_32

open CLRS.Chapter32

example (P T : List Nat) :
    (KMPExecution.execute P T).positions = naiveMatcher T P :=
  (KMPExecution.execute_correct P T).1

-- Three overlapping hits take one prefix and four scan control steps.
-- Computing list lengths and materializing these hits are outside the metric.
example : KMPExecution.execute [1,1] [1,1,1,1] = ⟨[0,1,2],1,4⟩ := by decide +kernel
example : (KMPExecution.execute [1,2,1] [1,2]).positions = [] := by decide +kernel
example : KMPExecution.execute [] [1,2] = ⟨[0,1,2],0,3⟩ := by decide +kernel

-- The last shift is a real empty-pattern match but it is not a stored suffix.
example (T : List Nat) : T.length ∈ naiveMatcher T [] ∧ T.length ∉ suffixArrayRange T [] := by
  simp [naiveMatcher_empty, suffixArrayRange_mem_iff]

example (T : List Nat) (i : Nat) : i ∈ suffixArrayRange T [] ↔ i < T.length := by
  simp [suffixArrayRange_mem_iff, isPrefix_empty]

-- A failed partial match makes a fallback before a later hit.
example : let r := KMPExecution.execute [1,1,2] [1,1,1,2]
    r.positions = [1] ∧ r.preparation = 3 ∧ r.matching = 5 := by decide +kernel
