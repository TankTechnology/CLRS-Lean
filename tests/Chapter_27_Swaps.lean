import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_27.Section_27_2_Maintaining_A_Search_List.Swaps

open CLRS.SearchList

#assert_axioms CLRS.SearchList.invDist_minimum
#assert_axioms CLRS.SearchList.trace_competitive
#assert_axioms CLRS.SearchList.scanPull_trace

example : IsLeast {n | Walk [1,2,3] [1,3,2] n} 1 :=
  invDist_minimum (by decide) (List.Perm.cons 1 (List.Perm.swap _ _ _))

example : IsLeast {n | Walk [1,2,3,4] [4,3,2,1] n} 6 := by
  have h : [1,2,3,4].Perm [4,3,2,1] := (List.reverse_perm _).symm
  have e : invDist [1,2,3,4] [4,3,2,1] = 6 := by decide
  rw [← e]
  exact invDist_minimum (by decide) h

example : Trace [3,3] [1,2,3] 6 := by
  have h : scanPull [3,3] [1,2,3] = 6 := by decide
  rw [← h]
  exact scanPull_trace (by simp)

example {i : ℕ} (h : Trace [3,3] [1,2,3] i) : 6 ≤ 4*i := by
  simpa [invDist_self_zero, show scanPull [3,3] [1,2,3] = 6 by decide] using
    trace_competitive h (by decide) (List.Perm.refl [1,2,3])

example : ¬ [1,1,2].Nodup ∧ position 2 [1,1,2] = 1 ∧ [1,1,2].idxOf 2 = 2 := by decide
