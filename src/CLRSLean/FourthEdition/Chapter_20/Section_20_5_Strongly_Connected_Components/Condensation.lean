import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.LinearKosaraju

/-!
# 20.5. Constructing the condensation DAG

Each nonempty component returned by Kosaraju is its own identifier. The
condensation graph retains an edge between two distinct identifiers exactly
when some original edge crosses between them. A finite set coalesces parallel
crossings. The maximum first-pass finish time strictly decreases on each edge,
so sorting by those times gives a topological order.

Looking up components, filtering sets and sorting the result are separate
from the two-pass controller cost of Kosaraju.
-/

namespace CLRS.Chapter22.Graph

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Look up the returned component containing this vertex. The empty set is
reserved for queries outside the graph. -/
noncomputable def componentId (v : V) : Finset V :=
  (G.kosarajuLinear.1.find? fun C => v ∈ C).getD ∅

theorem componentId_spec {v : V} (hv : v ∈ G.vertices) :
    G.componentId v ∈ G.kosarajuLinear.1 ∧ v ∈ G.componentId v := by
  obtain ⟨C, ⟨hC, hvC⟩, _⟩ := G.kosarajuLinear_isSCCPartition.2.2.2.2 v hv
  unfold componentId
  cases he : G.kosarajuLinear.1.find? (fun C => v ∈ C) with
  | none => exact (List.find?_eq_none.mp he C hC (by simp [hvC])).elim
  | some D => exact ⟨List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩

theorem componentId_eq {C : Finset V} {v : V} (hC : C ∈ G.kosarajuLinear.1) (hv : v ∈ C) :
    G.componentId v = C := by
  have hv' := G.kosarajuLinear_isSCCPartition.1 C hC hv
  exact (G.kosarajuLinear_isSCCPartition.2.2.2.2 v hv').unique
    (G.componentId_spec hv') ⟨hC, hv⟩

private theorem result_isSCC {C : Finset V} (hC : C ∈ G.kosarajuLinear.1) :
    G.IsSCC C := by
  obtain ⟨hs, hn, hc, hm, _⟩ := G.kosarajuLinear_isSCCPartition
  refine ⟨hn C hC, hs C hC, hc C hC, ?_⟩
  intro v hv h
  by_contra hne
  exact hm C hC v (Finset.mem_sdiff.mpr ⟨hv, hne⟩) h

/-- Identical identifiers characterize mutual reachability on the input graph. -/
theorem componentId_eq_iff {u v : V} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    G.componentId u = G.componentId v ↔ G.StronglyConnected u v := by
  obtain ⟨hC, huC⟩ := G.componentId_spec hu
  have h := G.result_isSCC hC
  constructor
  · intro e
    exact h.2.2.1 u huC v (by rw [e]; exact (G.componentId_spec hv).2)
  intro huv
  exact (G.componentId_eq hC (h.2.2.2 v hv fun w hw =>
    G.stronglyConnected_trans (h.2.2.1 w hw u huC) huv)).symm

/-- Build one adjacency row per returned component. -/
noncomputable def condensation : Graph (Finset V) where
  vertices := G.kosarajuLinear.1.toFinset
  adj C := if C ∈ G.kosarajuLinear.1 then
    G.kosarajuLinear.1.toFinset.filter fun D =>
      C ≠ D ∧ ∃ u ∈ C, ∃ v ∈ D, v ∈ G.adj u
    else ∅
  adj_sub := by
    intro C hC
    rw [if_pos (List.mem_toFinset.mp hC)]
    exact Finset.filter_subset _ _
  adj_outside := by intro C h; rw [if_neg (by simpa using h)]

/-- No internal edge survives. Every edge that survives has an original
witness and every crossing edge appears. -/
theorem condensation_adj_iff (C D : Finset V) :
    G.condensation.Adj C D ↔
      C ∈ G.kosarajuLinear.1 ∧ D ∈ G.kosarajuLinear.1 ∧
        C ≠ D ∧ ∃ u ∈ C, ∃ v ∈ D, G.Adj u v := by
  by_cases h : C ∈ G.kosarajuLinear.1 <;> simp [Adj, condensation, h]

theorem condensation_edge {u v : V} (h : G.Adj u v) :
    G.condensation.Adj (G.componentId u) (G.componentId v) ↔ ¬ G.StronglyConnected u v := by
  have hu := G.adj_mem_left h
  have hv := G.adj_sub _ hu h
  obtain ⟨hc, huc⟩ := G.componentId_spec hu
  obtain ⟨hd, hvd⟩ := G.componentId_spec hv
  rw [condensation_adj_iff, ← componentId_eq_iff G hu hv]
  exact ⟨fun e => e.2.2.1, fun hn => ⟨hc, hd, hn, u, huc, v, hvd, h⟩⟩

theorem condensation_decreases {C D : Finset V} (h : G.condensation.Adj C D) :
    G.maxFinish G.dfs D < G.maxFinish G.dfs C := by
  obtain ⟨hc, hd, hn, he⟩ := (G.condensation_adj_iff _ _).mp h
  exact G.scc_finish_time_order (G.result_isSCC hc) (G.result_isSCC hd)
    (fun e => hn (Finset.coe_injective e)) he

/-- Strict decrease along nonempty paths excludes cycles. -/
theorem condensation_isDAG : G.condensation.IsDAG := by
  have decreasing {C D : Finset V} (h : Relation.TransGen G.condensation.Adj C D) :
      G.maxFinish G.dfs D < G.maxFinish G.dfs C := by
    induction h with
    | single h => exact G.condensation_decreases h
    | tail _ h ih => exact (G.condensation_decreases h).trans ih
  exact fun _ h => (lt_irrefl _ (decreasing h))

/-- Order the identifiers by decreasing maximum finish time. -/
noncomputable def condensationOrder : List (Finset V) :=
  G.condensation.vertices.toList.mergeSort fun C D =>
    decide (G.maxFinish G.dfs D ≤ G.maxFinish G.dfs C)

theorem condensationOrder_topological : G.condensation.IsTopologicalOrder G.condensationOrder := by
  have hp : G.condensationOrder.Perm G.condensation.vertices.toList := List.mergeSort_perm _ _
  have mem (C) : C ∈ G.condensationOrder ↔ C ∈ G.condensation.vertices :=
    hp.mem_iff.trans Finset.mem_toList
  have sorted : G.condensationOrder.Pairwise (fun (C D : Finset V) =>
      G.maxFinish G.dfs D ≤ G.maxFinish G.dfs C) := by
    unfold condensationOrder
    apply (List.pairwise_mergeSort _ _ _).imp
    · simp
    · intro a b c
      simp only [decide_eq_true_eq]
      exact fun hab hbc => hbc.trans hab
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  refine ⟨hp.nodup_iff.mpr (Finset.nodup_toList _), mem, ?_⟩
  intro C hc D h
  have hd := (mem D).mpr (G.condensation.adj_sub C hc h)
  have hlt := G.condensation_decreases h
  by_contra! hrev
  rcases hrev.eq_or_lt with e | hgt
  · have he := (List.idxOf_inj hd).mp e
    subst D
    exact lt_irrefl _ hlt
  · have back := sorted.rel_get_of_lt
      (a := ⟨_, List.idxOf_lt_length_iff.mpr hd⟩)
      (b := ⟨_, List.idxOf_lt_length_iff.mpr ((mem C).mpr hc)⟩) hgt
    simp only [List.idxOf_get] at back
    exact hlt.not_ge back

end CLRS.Chapter22.Graph
