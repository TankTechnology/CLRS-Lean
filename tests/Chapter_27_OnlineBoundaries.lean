import CLRSLean.FourthEdition.Chapter_27

open CLRS

example (t : ℝ) (ht : 0 ≤ t) :
    0 < Elevator.optCost 2 5 t ∧ Elevator.cost 2 5 3 t ≤ 8/5 * Elevator.optCost 2 5 t := by
  have h := (Elevator.elevator_sharp_threshold 2 5 (by norm_num) (by norm_num)).2.1 t ht
  norm_num at h ⊢
  exact h

example : Elevator.cost 2 5 3 3 = 5 ∧ Elevator.cost 2 5 3 4 = 8 := by
  norm_num [Elevator.cost]

-- Position counts distinct preceding keys. Two physical entries can share one key.
example : SearchList.position 2 [1,1,2] = 1 ∧ ([1,1,2] : List Nat).idxOf 2 = 2 := by
  decide

example (xs : List Caching.Page) :
    OnlineCaching.lruMissesGo 2 [] xs ≤ 2 * (Caching.Belady.execute 2 xs).misses + 2 :=
  Caching.Belady.lru_le_belady (by decide) xs

open CLRS.SearchList in
example : mtfTotalCost [2, 2, 1] [1, 1, 2] ≤
    4 * strategyTotalCost (fun L _ => L) [2, 2, 1] [1, 1, 2] := by
  have h := mtf_four_competitive (fun L _ => L) [2, 2, 1] [1, 1, 2] [1, 1, 2]
    rfl (by simp) (by intros; rfl)
  rw [show invDist [1, 1, 2] [1, 1, 2] = 0 by decide] at h
  simpa using h

-- Reversing the comparator's initial order contributes one inversion.
open CLRS.SearchList in
example : mtfTotalCost [2, 2, 1] [1, 1, 2] ≤
    4 * strategyTotalCost (fun L _ => L) [2, 2, 1] [2, 1] + 2 := by
  have h := mtf_four_competitive (fun L _ => L) [2, 2, 1] [1, 1, 2] [2, 1]
    (by decide) (by simp) (by intros; rfl)
  rw [show invDist [1, 1, 2] [2, 1] = 1 by decide] at h
  exact h
