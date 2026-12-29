import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.Capacity

/-! # Empty-start paging at multiple capacities -/

open CLRS.Caching CLRS.Caching.Belady CLRS.OnlineCaching

example : execute 1 [1,2,1] = ⟨{1}, 3⟩ := by decide +kernel
example : execute 2 [1,2,1] = ⟨{2,1}, 2⟩ := by decide +kernel
example : execute 3 [] = ⟨∅, 0⟩ := by decide +kernel
example : execute 4 [1,1,2] = ⟨{2,1}, 2⟩ := by decide +kernel

-- Page 1 is needed first. Evicting 2 instead of 1 saves one miss over LRU.
private theorem sortedPair : ({1, 2} : Finset Page).sort (· ≤ ·) = [1, 2] := by
  rw [Finset.sort_insert _ (by simp) (by decide)]
  simp

private theorem four_misses : (execute 2 [1,2,3,1,2]).misses = 4 := by
  have hv : victim {2,1} [1,2] = 2 := by
    rw [victim, Finset.pair_comm, sortedPair]
    decide +kernel
  change 1 + (1 + (1 + (run 2 (insert 3 (({2,1} : Finset Page).erase (victim {2,1} [1,2]))) [1,2]).misses)) = 4
  rw [hv]
  decide +kernel
example : lruMissesGo 2 [] [1,2,3,1,2] = 5 := by decide +kernel

-- If both pages are dead, break the tie by the smaller page number.
example : execute 2 [2,1,3] = ⟨{3,2}, 3⟩ := by
  have hv : victim {1,2} [] = 1 := by
    rw [victim, sortedPair]
    decide +kernel
  change Result.mk (insert 3 (({1,2} : Finset Page).erase (victim {1,2} []))) 3 = _
  rw [hv]
  decide +kernel

example {cost : ℕ} {F : Finset CLRS.Caching.Page}
    (h : Schedule 2 ∅ [1,2,3,1,2] F cost) : 4 ≤ cost := by
  rw [← four_misses]
  exact CLRS.Caching.Belady.execute_optimal (by decide +kernel) h
