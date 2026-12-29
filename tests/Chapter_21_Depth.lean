import CLRSLean.FourthEdition.Chapter_21

open CLRS.MST Finset StatefulKruskal

private def tri : FiniteGraph (Fin 3) (Fin 3) where
  src := ![0,1,0]
  dst := ![1,2,2]
  vertices := univ
  edges := univ
  src_mem := by simp
  dst_mem := by simp

private noncomputable def components : ComponentOracle tri.toGraph := by
  classical
  refine ⟨fun A u => univ.filter (tri.ConnectedIn A u), ?_, ?_, ?_⟩
  · intro A v
    exact mem_filter.mpr ⟨mem_univ _, Graph.connected_refl _ _ _⟩
  · intro A u e he hu
    exact mem_filter.mpr ⟨mem_univ _, Graph.connected_trans (mem_filter.mp hu).2
      (Graph.connected_of_mem_edge he)⟩
  · intro A u e he hu
    exact mem_filter.mpr ⟨mem_univ _, Graph.connected_trans (mem_filter.mp hu).2
      (Graph.connected_symm (Graph.connected_of_mem_edge he))⟩

private theorem exactComponents : ExactComponentOracle tri.toGraph components := by
  intro A u v
  simp [components]

private theorem spans : tri.Spans tri.edges := by
  intro u _ v _
  have h (e) := Graph.connected_of_mem_edge (G := tri.toGraph) (A := tri.edges)
    (e := e) (Finset.mem_univ e)
  fin_cases u <;> fin_cases v <;>
    first | exact Graph.connected_refl _ _ _
          | exact h 0 | exact h 1 | exact h 2
          | exact Graph.connected_symm (h 0) | exact Graph.connected_symm (h 1)
          | exact Graph.connected_symm (h 2)

private def adj : ExecutablePrim.ArrayPrim.Adjacency tri where
  rows := #v[[(1,0),(2,2)],[(0,0),(2,1)],[(0,2),(1,1)]]
  represents := by intro u; fin_cases u <;> native_decide

private def prices : Fin 3 → ℕ := ![1,1,8]

example : tri.IsMinimumSpanningTree prices {0,1} := by
  have h := CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_minimum_spanning_tree adj
    components prices 0 exactComponents (by intros; exact mem_univ _) (mem_univ _) spans
  rw [show prim (ExecutablePrim.ArrayPrim.Indexed.execute adj prices 0).1 ∅ =
    ({0,1} : Finset (Fin 3)) by native_decide] at h
  exact h

example : ¬ tri.Spans ∅ := by
  intro hs
  have bad := Graph.connected_empty_iff.mp (hs 0 (mem_univ _) 1 (mem_univ _))
  exact (by decide : (0 : Fin 3) ≠ 1) bad

private theorem completeScan (es : List (Fin 3)) (hall : ∀ e ∈ tri.edges, e ∈ es) :
    tri.IsSpanningTree (scan tri.toGraph es (initial 3 (Fin 3))).selected := by
  have heq : connectivityAccept tri.toGraph = acceptByComponent tri.toGraph components := by
    funext A e
    apply Bool.eq_iff_iff.mpr
    simp [connectivityAccept, acceptByComponent, exactComponents A]
  rw [scan_initial_selected_eq_kruskal, heq]
  exact CLRS.MST.FiniteGraph.kruskal_spanning_tree_of_complete_exact_component tri
    components exactComponents es (empty_subset _) (by intros; exact mem_univ _) hall spans
    tri.isForest_empty

private theorem cheap : tri.IsSpanningTree {0,1} := by
  have h := completeScan [0,1,2] (by decide)
  rw [show (scan tri.toGraph [0,1,2] (initial 3 (Fin 3))).selected = {0,1} by native_decide] at h
  exact h

example : tri.IsSpanningTree {2,0} ∧ weight prices {0,1} < weight prices {2,0} := by
  have h := completeScan [2,0,1] (by decide)
  rw [show (scan tri.toGraph [2,0,1] (initial 3 (Fin 3))).selected = {2,0} by native_decide] at h
  exact ⟨h,by native_decide⟩

example : tri.ExchangePath {0,1} 2 0 := by
  obtain ⟨f,hf,hcross,hex⟩ :=
    CLRS.MST.FiniteGraph.exists_crossing_exchangePath_of_spanningTree tri
      (e := 2) (S := {0}) cheap (mem_univ _) (by unfold Graph.Crosses; decide)
  simp only [mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact hex
  · exact (show ¬ tri.Crosses {0} 1 by unfold Graph.Crosses; decide) hcross |>.elim

-- A prefix spanning three vertices leaves a fourth vertex isolated.
private def graph4 : CLRS.MST.Graph (Fin 4) (Fin 5) :=
  ⟨![0,1,0,2,2], ![1,2,2,2,3]⟩
private def prefixRun := scan graph4 [0,1] (initial 4 (Fin 5))

example : graph4.ConnectedIn prefixRun.selected 0 2 ∧ graph4.ConnectedIn prefixRun.selected 2 2 ∧
    ¬ graph4.ConnectedIn prefixRun.selected 2 3 := by
  have valid : Valid graph4 prefixRun := scan_initial_valid _ _
  have h := CLRS.MST.StatefulKruskal.accepts_eq_true_iff_not_connected valid
  refine ⟨Classical.byContradiction fun hn => ?_, Classical.byContradiction fun hn => ?_, (h 4).mp (by native_decide)⟩
  · exact (show accepts prefixRun graph4 2 ≠ true by native_decide) ((h 2).mpr hn)
  · exact (show accepts prefixRun graph4 3 ≠ true by native_decide) ((h 3).mpr hn)

example :
    let result := scan graph4 [0,1,2,2,3] (initial 4 (Fin 5))
    result.selected = prefixRun.selected ∧ prefixRun.cost < result.cost ∧
    result.cost ≤ 162 * CLRS.Chapter21.Analysis.inverseAckermann 4 := by
  intro result
  exact ⟨by native_decide, by native_decide,
    CLRS.MST.StatefulKruskal.scan_initial_cost_le_inverseAckermann graph4 [0,1,2,2,3]⟩
