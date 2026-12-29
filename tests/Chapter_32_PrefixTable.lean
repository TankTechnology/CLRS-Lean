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

example (s : ℕ) (hs : s = 0 ∨ s = 1) :
    s ∈ naiveMatcher [1,1,1] [1,1] ∧ matchesAt [1,1,1] [1,1] s = true := by
  have mem := naiveMatcher_complete [1,1,1] [1,1] s (by rcases hs with rfl | rfl <;> decide)
  exact ⟨mem, naiveMatcher_sound _ _ _ mem⟩

example : 2 ∈ naiveMatcher [0,1] [] := naiveMatcher_complete _ _ _ (by decide)

example (s : ℕ) : matchesAt [1] [1,1] s ≠ true := by
  intro h
  have mem := naiveMatcher_complete [1] [1,1] s h
  rw [show naiveMatcher [1] [1,1] = [] by decide] at mem
  simp at mem

example : 0 ∉ suffixArrayRange ([] : List Nat) [] ∧ 0 ∈ naiveMatcher ([] : List Nat) [] := by
  simp [suffixArrayRange_mem_iff, naiveMatcher_empty]
