import CLRSLean.FourthEdition.Chapter_15
import CLRSLean.Audit.Axioms

open CLRS.Caching CLRS.Caching.Belady.IndexedEviction

#assert_axioms CLRS.Caching.Belady.IndexedEviction.execute_correct
#assert_axioms CLRS.Caching.Belady.IndexedEviction.execute_optimal
#assert_axioms CLRS.Caching.Belady.IndexedEviction.prepare_correct
#assert_axioms CLRS.Caching.Belady.IndexedEviction.minimum_eq

-- The backward pass identifies the final 8 as the next request for the first 8.
example : (prepare [8,3,8]).requests = [⟨8,3,1⟩, ⟨3,2,0⟩, ⟨8,1,0⟩] := by native_decide

-- Two fills, a hit and a tied full miss. Neither resident returns, so the
-- smaller resident page is evicted despite its later insertion.
private def mixed : List Page := [8,3,8,1]
example : let t := execute 2 mixed
    t.states = [{8}, {8,3}, {8,3}, {8,1}] ∧ t.result.misses = 3 ∧
    t.preprocessOps = 8 ∧ t.priorityOps = 7 := by native_decide

example : (execute 2 [1,2,3,1]).result.resident = {1,3} ∧
    (execute 2 []).priorityOps = 0 := by native_decide

example (xs : List Page) : let r := execute 2 xs
    r.result = Belady.execute 2 xs ∧ r.states = reference 2 ∅ xs ∧
    r.preprocessOps + r.priorityOps ≤ 5 * xs.length := by
  obtain ⟨result, trace, pre, ops⟩ := CLRS.Caching.Belady.IndexedEviction.execute_correct (k := 2) (by decide) xs
  exact ⟨result, trace, by omega⟩

example (C : Finset Page) (c : Nat) (h : CLRS.OnlineCaching.Schedule 2 ∅ mixed C c) :
    3 ≤ c :=
  (show (execute 2 mixed).result.misses = 3 by native_decide) ▸
    (CLRS.Caching.Belady.IndexedEviction.execute_optimal (k := 2) (by decide) mixed).2 (show c ∈ _ from ⟨C,h⟩)

#assert_axioms CLRS.Caching.Belady.IndexedEviction.update_correct
#assert_axioms CLRS.Caching.Belady.IndexedEviction.update_charge

-- Check each branch in isolation, including a hit after the cache is full.
example : (execute 2 [8]).priorityOps = 1 ∧
    (execute 2 [8,3,8]).priorityOps = 4 ∧
    (execute 2 [8,3,1]).priorityOps = 5 := by native_decide
