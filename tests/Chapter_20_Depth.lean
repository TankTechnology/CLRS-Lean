import CLRSLean.FourthEdition.Chapter_20

open CLRS.Chapter22 Graph Finset

private def pair : Graph (Fin 3) :=
  ⟨univ, ![{1},{0},∅],by simp,by simp⟩

example : ∃ p, pair.IsPath p ∧ p.head? = some 0 ∧ p.getLast? = some 1 ∧ p.length < 4 := by
  have h01 : pair.Reachable 0 1 := pair.reachable_adj (by unfold CLRS.Chapter22.Graph.Adj; decide)
  have h10 : pair.Reachable 1 0 := pair.reachable_adj (by unfold CLRS.Chapter22.Graph.Adj; decide)
  obtain ⟨p,hp,a,b⟩ := CLRS.Chapter22.Graph.exists_isPath_of_reachable pair (mem_univ _)
    (pair.reachable_trans (pair.reachable_trans h01 h10) h01)
  exact ⟨p,hp,a,b,lt_of_le_of_lt hp.2.length_le_card (by simp)⟩

example :
    let G : Graph Bool := ⟨{false}, fun _ => ∅, by simp, by simp⟩
    G.Reachable true true ∧ true ∉ G.vertices ∧
    ∃ p, G.IsPath p ∧ p.head? = some false ∧ p.getLast? = some false := by
  intro G
  exact ⟨G.reachable_refl _, by decide,
    CLRS.Chapter22.Graph.exists_isPath_of_reachable G (by decide) (G.reachable_refl _)⟩

private def chain : Graph (Fin 3) := ⟨univ, ![{1},{2},∅],by simp,by simp⟩
private def blocked : DFSState (Fin 3) :=
  { dfsInit with color := fun u => if u = 1 then Color.black else Color.white }

private theorem fuel (s : DFSState (Fin 3)) : 4 ≥ (chain.whiteReachableSet s 0).card + 1 := by
  have h := card_le_univ (chain.whiteReachableSet s 0)
  simp at h
  omega

example : (chain.dfsVisit 4 0 dfsInit).color 2 = Color.black ∧
    (chain.dfsVisit 4 0 blocked).color 2 ≠ Color.black := by
  have h := CLRS.Chapter22.Graph.dfsVisit_blackens_iff_whiteReachable chain
    (u := 0) (v := 2) (s := dfsInit) rfl (mem_univ _) rfl (fuel _)
  have hb := CLRS.Chapter22.Graph.dfsVisit_blackens_iff_whiteReachable chain
    (u := 0) (v := 2) (s := blocked) rfl (mem_univ _) rfl (fuel _)
  rw [mem_whiteReachableSet_iff _ (mem_univ _)] at h hb
  constructor
  · exact h.mpr (.tail (.tail .refl ⟨show chain.Adj 0 1 by unfold CLRS.Chapter22.Graph.Adj; decide,rfl⟩)
      ⟨by unfold CLRS.Chapter22.Graph.Adj; decide,rfl⟩)
  · intro ht
    have aux (v) (hv : chain.WhiteReachable blocked 0 v) : v = 0 := by
      induction hv with
      | refl => rfl
      | tail _ he ih =>
        subst_vars
        have hbad : ∀ j, j ∈ chain.adj 0 → blocked.color j ≠ Color.white := by decide
        exact (hbad _ he.1 he.2).elim
    exact (by decide : (2 : Fin 3) ≠ 0) (aux 2 (hb.mp ht))

example (a b : Fin 3) (edge : pair.Adj a b)
    (earlier : discoveryTime pair.dfs a < discoveryTime pair.dfs b) :
    IsDFSAncestor pair.dfs a b ∧ ¬ intervalNestedInside pair.dfs 0 2 ∧
      ¬ intervalNestedInside pair.dfs 2 0 := by
  have ne : a ≠ b := by rintro rfl; exact lt_irrefl _ earlier
  have preserve (i j) (h : pair.Reachable i j) : (i = 2 ↔ j = 2) := by
    induction h with
    | refl => rfl
    | tail _ he ih =>
      have aux : ∀ x y, y ∈ pair.adj x → (x = 2 ↔ y = 2) := by decide
      exact ih.trans (aux _ _ he)
  have avoid (i j) (hne : i ≠ j) (h : intervalNestedInside pair.dfs i j) :=
    preserve i j (pair.IsDFSAncestor_reachable
      ((CLRS.Chapter22.Graph.intervalNestedInside_dfs_iff_ancestor pair (mem_univ _)
        (mem_univ _) hne).mp h))
  exact ⟨(CLRS.Chapter22.Graph.intervalNestedInside_dfs_iff_ancestor pair (mem_univ _)
    (mem_univ _) ne).mp (pair.dfs_edge_discovery_lt_implies_intervalNestedInside edge earlier),
    fun h => (by decide : (0 : Fin 3) ≠ 2) ((avoid 0 2 (by decide) h).mpr rfl),
    fun h => (by decide : (0 : Fin 3) ≠ 2) ((avoid 2 0 (by decide) h).mp rfl)⟩

private def diamond : Graph (Fin 5) :=
  ⟨univ, ![{1,2},{3},{3},∅,∅],by simp,by simp⟩

example :
    let order := diamond.topologicalSort
    order.count 4 = 1 ∧ ∀ i ∈ ({1,2} : Finset (Fin 5)),
      order.idxOf 0 < order.idxOf i ∧ order.idxOf i < order.idxOf 3 := by
  have grow : ∀ i j, j ∈ diamond.adj i → i < j := by decide
  have dag : diamond.IsDAG := by
    intro i h
    have aux (j) (hij : Relation.TransGen diamond.Adj i j) : i < j := by
      induction hij with
      | single h => exact grow _ _ h
      | tail _ h ih => exact lt_trans ih (grow _ _ h)
    exact lt_irrefl _ (aux i h)
  obtain ⟨hn,hm,ho⟩ := CLRS.Chapter22.Graph.topologicalSort_isTopologicalOrder diamond dag
  intro order
  refine ⟨List.count_eq_one_of_mem hn ((hm _).mpr (mem_univ _)), ?_⟩
  intro i hi
  rw [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl <;>
    exact ⟨ho _ (mem_univ _) _ (by decide),ho _ (mem_univ _) _ (by decide)⟩

-- Two directed two-cycles, with one bridge whose orientation can be flipped.
private def cycles (reverse : Bool) : Graph (Fin 4) :=
  ⟨univ, if reverse then ![{1},{0},{3,0},{2}] else ![{1,2},{0},{3},{2}],by simp,by simp⟩

example (rev : Bool) :
    let G := cycles rev
    let u : Fin 4 := if rev then 2 else 0
    let v : Fin 4 := if rev then 0 else 2
    G.maxFinish G.dfs (G.sccOf v) < G.maxFinish G.dfs (G.sccOf u) := by
  intro G u v
  let level (x : Fin 4) := if rev then 3 - x.val else x.val
  let side (x : Fin 4) := level x / 2
  have inc : ∀ x y, y ∈ G.adj x → side x ≤ side y := by
    dsimp only [G, side, level]
    cases rev <;> decide
  have lt : side u < side v := by dsimp only [side, level, u, v]; cases rev <;> decide
  have mono (z) (h : G.Reachable v z) : side v ≤ side z := by
    induction h with
    | refl => rfl
    | tail _ he ih => exact ih.trans (inc _ _ he)
  have self (x) : x ∈ G.sccOf x := ⟨G.reachable_refl _, G.reachable_refl _⟩
  have ne : G.sccOf u ≠ G.sccOf v := by
    intro he
    have h : u ∈ G.sccOf v := he ▸ self u
    exact lt.not_ge (mono u h.1)
  refine CLRS.Chapter22.Graph.scc_finish_time_order G (G.isSCC_sccOf (mem_univ _))
    (G.isSCC_sccOf (mem_univ _)) ne ⟨u,self _,v,self _,?_⟩
  dsimp only [CLRS.Chapter22.Graph.Adj, G, u, v]
  cases rev <;> decide
