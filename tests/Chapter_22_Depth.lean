import CLRSLean.FourthEdition.Chapter_22

open CLRS.Chapter24 WeightedGraph

-- The direct edge is dominated. The two middle vertices lie on a
-- zero-weight cycle with one negative edge. Vertex 3 is isolated.
private def g : WeightedGraph (Fin 4) where
  edges := {(0,1),(0,2),(1,2),(2,1)}
  w := fun i j => if i = 0 then (if j = 1 then 2 else 4) else if i = 1 then -1 else 1

private def rows : g.SparseRows where
  data := #v[[1,2], [2], [1], []]
  mem := by decide
  nodup := by decide

private noncomputable def labels (z : ℝ) : Fin 4 → ℝ := ![0,2,1,z]
private theorem feasible (z : ℝ) (i j : Fin 4) (h : (i,j) ∈ g.edges) :
    labels z j ≤ labels z i + g.w i j := by
  simp [g] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [g, show labels z 2 = 1 by rfl, show (2 : Fin 4) ≠ 1 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show labels z 0 = 0 by rfl, show labels z 1 = 2 by rfl]

private theorem noCycle : g.NoNegCycle := by
  intro u p hp
  have h := g.le_add_walkWeight_of_potential _ (feasible 0) u u p hp
  linarith

private theorem unreachable : ¬ ∃ p, g.IsWalkFrom 0 3 p := by
  rintro ⟨p,hp⟩
  have h := g.le_add_walkWeight_of_potential _ (feasible (walkWeight g.w p + 1)) 0 3 p hp
  change walkWeight g.w p + 1 ≤ 0 + walkWeight g.w p at h
  linarith

private theorem route : g.IsWalkFrom 0 2 [0,1,2] := ⟨by simp [g, Adj], rfl, rfl⟩

private theorem best : (↑(walkWeight g.w [0,1,2]) : WithTop ℝ) = g.shortestDist 0 2 := by
  refine le_antisymm ?_ (g.shortestDist_le_walkWeight noCycle 0 2 _ route)
  rcases (g.shortestDist_isShortestDist noCycle 0 2).2 with he | ⟨p,hp,h⟩
  · rw [he]; exact le_top
  rw [← h, WithTop.coe_le_coe]
  have hlow := g.le_add_walkWeight_of_potential _ (feasible 0) 0 2 p hp
  norm_num [labels] at hlow
  rw [show walkWeight g.w [0,1,2] = 1 by norm_num [g, walkWeight]]
  exact hlow

example : ∃ paths p, g.bellmanFordPaths 0 = some paths ∧ paths 3 = none ∧
    paths 2 = some p ∧ g.IsWalkFrom 0 2 p ∧ p.Nodup ∧ walkWeight g.w p = 1 := by
  have h := (g.bellmanFord_eq_some_iff 0 _).mpr ⟨NoNegCycle.not_reachable g noCycle, rfl⟩
  obtain ⟨paths, hs, hv⟩ := CLRS.Chapter24.WeightedGraph.bellmanFordPaths_spec g h
  have hi := (hv 3).1.mpr ((g.noPath_iff_top noCycle 0 3).mpr unreachable)
  cases he : paths 2 with
  | none => exact ((g.noPath_iff_top noCycle 0 2).mp ((hv 2).1.mp he) ⟨_, route⟩).elim
  | some p =>
    obtain ⟨hw,hn,hwgt⟩ := (hv 2).2 _ he
    refine ⟨_, _, hs, hi, he, hw, hn, ?_⟩
    have eq := WithTop.coe_injective (hwgt.trans best.symm)
    exact eq.trans (by norm_num [g, walkWeight])

example : (g.bellmanFordWithCost 0).2 = 16 ∧
    (({g with edges := insert (3,3) g.edges, w := fun i j =>
        if i = 3 then -1 else g.w i j} : WeightedGraph (Fin 4)).bellmanFordWithCost 0).2 = 20 := by
  rw [CLRS.Chapter24.WeightedGraph.bellmanFordWithCost_edgeVisits,
    CLRS.Chapter24.WeightedGraph.bellmanFordWithCost_edgeVisits]
  simp only [Fintype.card_fin]
  decide

private def tied : WeightedGraph (Fin 4) := {g with w := fun _ _ => 0}
private def tiedRows : tied.SparseRows := ⟨rows.data, rows.mem, rows.nodup⟩

-- The work bound remains valid when the theorem about Dijkstra distances
-- cannot be used. Replacing the weights by zero creates a tie.
example : ¬ g.Nonneg ∧ (g.sparseDijkstra rows 0).2 ≤ 60 ∧
    (tied.sparseDijkstra tiedRows 0).2 ≤ 60 := by
  refine ⟨fun h => ?_, (CLRS.Chapter24.WeightedGraph.sparseDijkstra_cost_le g rows 0).trans
    (by decide), (CLRS.Chapter24.WeightedGraph.sparseDijkstra_cost_le tied tiedRows 0).trans (by decide)⟩
  have bad := h 1 2 (by decide)
  norm_num [g] at bad

example : g.shortestDist 0 1 = 2 ∧ g.shortestDist 0 0 = 0 := by
  have h₁ := CLRS.Chapter24.WeightedGraph.subpath_isShortest g noCycle
    (s := 0) (u := 1) (v := 2) (l₁ := [0]) (l₂ := [2])
    ⟨by simp [g, Adj], rfl, rfl⟩ ⟨by simp [g, Adj], rfl, rfl⟩ best
  have h₀ := CLRS.Chapter24.WeightedGraph.subpath_isShortest g noCycle
    (s := 0) (u := 0) (v := 2) (l₁ := []) (l₂ := [1,2])
    ⟨by simp, rfl, rfl⟩ route best
  rw [← h₁, ← h₀]
  norm_num [g, walkWeight]

example : (g.tightGraph 0).Reachable 0 2 ∧ ¬ (g.tightGraph 0).Adj 0 2 ∧
    ¬ (g.tightGraph 0).Reachable 0 3 := by
  refine ⟨(CLRS.Chapter24.WeightedGraph.tightGraph_reachable_iff g noCycle _ _).mpr ⟨_, route⟩,
    ?_, fun h => unreachable ((CLRS.Chapter24.WeightedGraph.tightGraph_reachable_iff g noCycle _ _).mp h)⟩
  intro h
  have h₀ := CLRS.Chapter24.WeightedGraph.subpath_isShortest g noCycle
    (s := 0) (u := 0) (v := 2) (l₁ := []) (l₂ := [1,2])
    ⟨by simp, rfl, rfl⟩ route best
  have hbad := ((g.tightGraph_adj _ _ _).mp h).2
  rw [← best, ← h₀] at hbad
  norm_num [g, walkWeight, show (2 : Fin 4) ≠ 1 by decide] at hbad
