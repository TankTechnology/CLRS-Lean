import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_22.Section_22_1_Bellman_Ford.CertifiedFailure

open CLRS.Chapter24 WeightedGraph BellmanFord

#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordCertified_refines
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordCertified_spec
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordCertified_failure
#assert_axioms CLRS.Chapter24.WeightedGraph.BellmanFord.findSplit_spec

private def loop (attached : Bool) : WeightedGraph (Fin 3) where
  edges := if attached then {(0,1),(1,2),(2,2)} else {(2,2)}
  w u _ := if u = 2 then -1 else 1

example : ((loop false).bellmanFordCertified 0).witness = none := by
  have hn : ¬ (loop false).ReachableNegativeCycle 0 := by
    have ha (v p) (h : (loop false).IsWalkFrom 0 v p) : p = [0] ∧ v = 0 := by
      cases p with
      | nil => simpa using h.head
      | cons i t =>
        have hi : i = 0 := by simpa using h.head
        subst i
        cases t with
        | nil => exact ⟨rfl, (show (0 : Fin 3) = v by simpa using h.last).symm⟩
        | cons j t =>
          have he := h.chain.rel_head
          simp [Adj, loop, show (0 : Fin 3) ≠ 2 by decide] at he
    rintro ⟨x,p,c,hp,hc,hw⟩
    obtain ⟨_, rfl⟩ := ha _ _ hp
    rw [(ha _ _ hc).1] at hw
    simp at hw
  have hr : ((loop false).bellmanFordCertified 0).result =
      some ((loop false).shortestDist 0) :=
    (show ((loop false).bellmanFordCertified 0).result = (loop false).bellmanFord 0 from
      congrArg Prod.fst ((loop false).bellmanFordCertified_refines 0)).trans
      (((loop false).bellmanFord_eq_some_iff 0 _).mpr ⟨hn,rfl⟩)
  have h := ((loop false).bellmanFordCertified_spec 0).1
  rw [hr] at h
  exact (show _ ∧ _ from h).1

example :
    let G := loop true
    let r := G.bellmanFordCertified 0
    r.visits = 9 ∧ r.probes ≤ 6 ∧
    ∃ w, r.witness = some w ∧ G.IsWalkFrom 0 w.entry w.path ∧
      G.IsWalkFrom w.entry w.entry w.cycle ∧ walkWeight G.w w.cycle < 0 := by
  intro G r
  have neg : G.ReachableNegativeCycle 0 := by
    refine ⟨2,[0,1,2],[2,2],⟨?_,rfl,rfl⟩,⟨?_,rfl,rfl⟩,?_⟩ <;> norm_num [G,Adj,loop]
  have hc : r.visits = (G.bellmanFordWithCost 0).2 := congrArg Prod.snd (G.bellmanFordCertified_refines 0)
  rw [bellmanFordWithCost_edgeVisits] at hc
  have hp : 2 * r.probes ≤ 4 * 3 := by simpa using (G.bellmanFordCertified_spec 0).2
  exact ⟨hc.trans (by rw [Fintype.card_fin]; decide),by omega,G.bellmanFordCertified_failure 0 neg⟩

example :
    let r := findSplit [0,1,2,2]
    r.2 = 6 ∧ r.1.map (fun c => c.failure.path) = some [0,1,2] ∧
      r.1.map (fun c => c.failure.cycle) = some [2,2] := by decide
