import CLRSLean.FourthEdition.Chapter_26

open CLRS.Chapter27

private def tree : SpawnTree := .spawn (.leaf 7) (.spawn (.leaf 1) (.leaf 2))
example : tree.work = 12 ∧ tree.span = 8 := by decide
example : tree.span ≤ tree.work := SpawnTree.span_le_work tree

-- The children become ready together after their parent takes one tick.
private def fork : CompDAG where
  n := 3
  node_work := fun i => if i < 3 then 1 else 0
  edges := [(0, 1), (0, 2)]
  h_edges_in_bounds := by decide
  h_edges_forward := by decide

example : (fork.greedySchedule 1 (by decide)).time = 3 ∧
    (fork.greedySchedule 2 (by decide)).time = 2 := by native_decide

example (p : ℕ) (hp : 0 < p) :
    let sched := fork.greedySchedule p hp
    fork.remainingWork sched.finalState = 0 ∧ sched.time ≤ fork.work / p + fork.span :=
  ⟨fork.greedySchedule_final_work_eq_zero p hp,
    fork.greedySchedule_time_le_work_div_add_span p hp⟩

-- At the fork the shorter branch finishes two ticks before the longer one.
private def uneven : CompDAG := fork.withWork fun i => if i = 1 then 3 else 1

example : (uneven.greedySchedule 2 (by decide)).time = 4 ∧
    (uneven.greedySchedule 2 (by decide)).time ≤ uneven.work / 2 + uneven.span :=
  ⟨by native_decide, uneven.greedySchedule_time_le_work_div_add_span 2 (by decide)⟩
