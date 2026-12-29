import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.S5_SparseExecution
open CLRS.Chapter26 CLRS.Chapter26.SparseEK Finset
noncomputable section

#assert_axioms residual_mem_support
#assert_axioms CapacityInput.prepare_storage
#assert_axioms bfs_work_le
#assert_axioms Timeline.augmentation_count_sparse
#assert_axioms recoverParents_spec
#assert_axioms search_none_iff
#assert_axioms augmentWithCost_refines
#assert_axioms augmentWithCost_work
#assert_axioms execute_maximal
#assert_axioms execute_augmentations_le
#assert_axioms execute_work_bound
#assert_axioms execute_work_empty
#assert_axioms execute_work_uniform

-- Actual stored-parent traversal, including the root and absent-parent boundaries.
example : (recoverParents (fun v : Nat => if v=2 then some 1 else if v=1 then some 0 else none)
    2 2).vertices = [0,1,2] := by decide
example : (recoverParents (fun v : Nat => if v=2 then some 1 else if v=1 then some 0 else none)
    2 2).work = 8 := by decide
example : (recoverParents (fun _ : Nat => none) 0 7).vertices = [7] := by decide
example : (recoverParents (fun _ : Nat => none) 3 7).work = 3 := by decide
example : (edgesWithCost ([0,1,2] : List Nat)).1 = [(0,1),(1,2)] := by decide
example : (edgesWithCost ([] : List Nat)).2 = 0 := by decide

-- Both flow directions update, and unrelated entries remain unchanged.
example : (updateAll (fun _ : Nat × Nat => 0) 3 [(0,1),(1,2)]).cells (1,0) = -3 := by
  norm_num [updateAll,pushPair,bump,Function.update]
example : (updateAll (fun _ : Nat × Nat => 0) 3 [(0,1),(1,2)]).cells (0,2) = 0 := by
  norm_num [updateAll,pushPair,bump,Function.update]
example : (updateAll (fun _ : Nat × Nat => 0) 3 [(0,1),(1,2)]).work = 8 := by
  simp [updateAll_work]

-- Arbitrarily many isolated vertices do not reintroduce V into each BFS bound.
private def oneArc (n : Nat) : FlowNetwork (Fin (n+2)) where
  c u v := if u=0 ∧ v=1 then 1 else 0
  s := 0
  t := 1
  hc_nonneg u v := by split <;> norm_num
  hc_self u := by
    split
    · rename_i h
      have : (0 : Fin (n+2)) = 1 := h.1.symm.trans h.2
      have := congrArg Fin.val this
      simp at this
    · rfl
  hs_ne_t := by intro h; have := congrArg Fin.val h; simp at this

private def oneArcInput (n : Nat) : CapacityInput (oneArc n) where
  arcs := [(0,1)]
  nodup := by simp
  mem_iff u v := by simp [oneArc]; split <;> simp_all

private theorem oneArc_card (n : Nat) : (positiveArcs (oneArc n)).card = 1 := by
  simpa [oneArcInput] using (oneArcInput n).length_eq.symm

example (n : Nat) : (execute (oneArcInput n)).flow.isMaximal := execute_maximal _
example (n : Nat) : (execute (oneArcInput n)).augmentations ≤ 2*(n+2) := by
  simpa [oneArc_card] using execute_augmentations_le (oneArcInput n)
example (n : Nat) : (execute (oneArcInput n)).work ≤ 130*(n+2) := by
  simpa [oneArc_card] using execute_work_bound (oneArcInput n) (by rw [oneArc_card]; omega)
example (n : Nat) : (costedResidualBFS (prepare (oneArcInput n).arcs).adjacency
    (zeroFlow (oneArc n))).work ≤ 11 := by
  have hb := bfs_work_le (oneArcInput n) (zeroFlow (oneArc n))
  have hs := support_card_le (oneArc n)
  rw [oneArc_card] at hs
  omega

private def noArcs : FlowNetwork (Fin 2) where
  c _ _ := 0
  s := 0
  t := 1
  hc_nonneg _ _ := le_rfl
  hc_self _ := rfl
  hs_ne_t := by decide
private def noArcsInput : CapacityInput noArcs where
  arcs := []
  nodup := by simp
  mem_iff _ _ := by simp [noArcs]
private theorem noArcs_card : (positiveArcs noArcs).card = 0 := by
  simpa [noArcsInput] using noArcsInput.length_eq.symm
example : (execute noArcsInput).flow.isMaximal := execute_maximal _
example : (execute noArcsInput).augmentations = 0 := by
  have := execute_augmentations_le noArcsInput
  simpa [noArcs_card] using this
example : (execute noArcsInput).work ≤ 4 := by
  simpa using execute_work_empty noArcsInput noArcs_card

-- A failed first search makes one BFS call, independent of the fuel cap.
example : (executeEarly noArcsInput).searches = 1 := by
  rw [executeEarly_searches]
  have h := executeEarly_augmentations_le noArcsInput
  simp [noArcs_card] at h
  rw [h]

example : (executeEarly noArcsInput).work ≤ 4 := by
  simpa using executeEarly_work_empty noArcsInput noArcs_card

-- A single arc must be saturated even when all other vertices are isolated.
private theorem saturated (n : ℕ) : (executeEarly (oneArcInput n)).flow.f 0 1 = 1 := by
  let r := executeEarly (oneArcInput n)
  have hc : (oneArc n).c 0 1 = 1 := by simp [oneArc]
  rw [← hc]
  apply le_antisymm (r.flow.hcapacity _ _)
  apply le_of_not_gt
  intro hl
  have edge : r.flow.residualEdge 0 1 := sub_pos.mpr hl
  exact r.flow.not_maximal_of_hasAugmentingPath
    (Relation.ReflTransGen.single edge) (executeEarly_maximal _)

example (n : ℕ) : (executeEarly (oneArcInput n)).flow.residualEdge 1 0 := by
  change 0 < (oneArc n).c 1 0 - (executeEarly (oneArcInput n)).flow.f 1 0
  rw [(executeEarly (oneArcInput n)).flow.hskew_symm 1 0, saturated]
  linarith [(oneArc n).hc_nonneg 1 0]

example (n : ℕ) : (executeEarly (oneArcInput n)).cut = {0} := by
  let r := executeEarly (oneArcInput n)
  obtain ⟨hs, ht, _⟩ := executeEarly_cut (oneArcInput n)
  have hcut : r.cut = (residualBFS r.flow).visited :=
    (executeEarly_refines (oneArcInput n)).2.2.2.2.2
  ext v
  rw [Finset.mem_singleton]
  refine ⟨fun hv => ?_, by rintro rfl; exact hs⟩
  have hv' : v ∈ (residualBFS r.flow).visited := hcut ▸ hv
  rcases Finset.mem_insert.mp (residualBFS_visited_subset r.flow hv') with he | he
  · exact he
  · obtain ⟨⟨a,b⟩,h,rfl⟩ := Finset.mem_image.mp he
    rw [mem_support] at h
    have cases' : b = 1 ∨ b = 0 := by
      simp only [oneArc] at h
      split_ifs at h <;> simp_all
    exact cases'.resolve_left (fun hb => ht (show (1 : Fin (n+2)) ∈ r.cut from hb ▸ hv))

example (n : ℕ) : (executeEarly (oneArcInput n)).work ≤ 130*(n+2) := by
  simpa [oneArc_card] using executeEarly_work_bound (oneArcInput n) (by rw [oneArc_card]; omega)

-- Reversing a residual update cancels the old forward and reverse entries.
example : (updateAll (fun _ : Nat × Nat => 0) 3 [(0,1),(1,0)]).cells (0,1) = 0 := by
  norm_num [updateAll, pushPair, bump, Function.update]

-- One positive arc reaches vertex 1 but leaves the sink isolated. The
-- reference budget is seven searches. The first failure saves real work.
private def isolated : FlowNetwork (Fin 3) :=
  { oneArc 1 with t := 2, hs_ne_t := by decide }

private def isolatedInput : CapacityInput isolated where
  arcs := [(0,1)]
  nodup := by simp
  mem_iff u v := by simp [isolated, oneArc]; split <;> simp_all

example : (executeEarly isolatedInput).searches = 1 ∧
    (executeEarly isolatedInput).work < (execute isolatedInput).work := by
  have hn : ¬ (zeroFlow isolated).hasAugmentingPath := by
    intro h
    change Relation.ReflTransGen (zeroFlow isolated).residualEdge 0 2 at h
    cases h with
    | tail prev h =>
      rename_i v
      change 0 < isolated.c v 2 - 0 at h
      norm_num [isolated, oneArc, show (2 : Fin 3) ≠ 1 by decide] at h
  let A := (prepare isolatedInput.arcs).adjacency
  have hp := (search_none_iff isolatedInput A rfl _).2 hn
  have hw := search_work_of_none isolatedInput A rfl _ hp
  have hle := Early.work_mono isolatedInput A rfl (show 2 ≤ 7 by decide)
  change (iterate isolatedInput A rfl 2).work ≤ (iterate isolatedInput A rfl 7).work at hle
  have hs (w : ℕ) : step isolatedInput A rfl ⟨zeroFlow isolated, w, 0⟩ =
      ⟨zeroFlow isolated, w + (search isolatedInput A rfl (zeroFlow isolated)).work, 0⟩ := by
    simp only [step, hp]
  have htwo : (iterate isolatedInput A rfl 2).work =
      2 * (search isolatedInput A rfl (zeroFlow isolated)).work := by
    rw [iterate_succ _ _ _ 1, iterate_succ _ _ _ 0, iterate_zero, hs, hs]
    simp [two_mul]
  rw [htwo] at hle
  have cap : (prepare isolatedInput.arcs).work *
      countVertices (Finset.univ.toList : List (Fin 3)) = 6 := by
    simp [prepare_work, countVertices_eq, isolatedInput]
  simp only [executeEarly, execute, cap]
  rw [Early.run_failure isolatedInput A rfl 6 _ hp]
  simp only [step, hp, Nat.zero_add, Nat.add_lt_add_iff_left, true_and]
  change (search isolatedInput A rfl (zeroFlow isolated)).work <
    (iterate isolatedInput A rfl 7).work
  omega
