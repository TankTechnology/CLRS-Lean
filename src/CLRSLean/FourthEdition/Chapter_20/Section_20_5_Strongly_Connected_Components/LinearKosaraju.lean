import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.LinearSCC
import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.LinearTranspose
import CLRSLean.FourthEdition.Chapter_20.Section_20_4_Topological_Sort

/-!
# 20.5. Kosaraju with a linear controller

The transpose builder scatters edges once. The first DFS pushes each vertex
on finish. The second DFS takes roots from that stack and records each new
tree directly. Neither pass sorts timestamps or filters the vertex set for
each component. The following equalities count controller operations in the
finite adjacency model, excluding the implementation of tables and finite sets.
-/

namespace CLRS.Chapter22.Graph

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- On a DAG, the first pass alone also solves the ordering problem of §20.4. -/
theorem finishOrderWithCost_isTopologicalOrder (hDAG : G.IsDAG) :
    G.IsTopologicalOrder G.finishOrderWithCost.1 := by
  obtain ⟨hp, hdec, _⟩ := G.finishOrderWithCost_spec
  have mem (u : V) : u ∈ G.finishOrderWithCost.1 ↔ u ∈ G.vertices :=
    hp.mem_iff.trans Finset.mem_toList
  refine ⟨hp.nodup_iff.mpr G.vertices.nodup_toList, mem, ?_⟩
  intro u hu v hv
  have hlt := G.dfs_finish_time_decreases_on_dag_edge hDAG hv
  have hu' := (mem u).mpr hu
  have hv' := (mem v).mpr (G.adj_sub u hu hv)
  by_contra! hrev
  rcases hrev.eq_or_lt with heq | hgt
  · have he := (List.idxOf_inj hv').mp heq
    subst v
    exact lt_irrefl _ hlt
  · have back := hdec.rel_get_of_lt
      (a := ⟨_, List.idxOf_lt_length_iff.mpr hv'⟩)
      (b := ⟨_, List.idxOf_lt_length_iff.mpr hu'⟩) hgt
    simp only [List.idxOf_get] at back
    exact (lt_asymm hlt back)

/-- Build the transpose and run both DFS passes, retaining their combined work. -/
noncomputable def kosarajuLinear : List (Finset V) × Nat :=
  let reverse := G.transposeWithCost
  let passes := G.kosarajuPasses reverse.1
  (passes.1, reverse.2 + passes.2)

/-- The output partitions the vertices into maximal strongly connected sets. -/
theorem kosarajuLinear_isSCCPartition : G.IsSCCPartition G.kosarajuLinear.1 := by
  simpa only [kosarajuLinear, transposeWithCost_result] using G.kosarajuPasses_isSCCPartition

/-- Each pass charges a root test and a finish push per vertex and one scan
per edge. Building the transpose adds one row visit and one push per edge. -/
theorem kosarajuLinear_cost_eq :
    G.kosarajuLinear.2 = 5 * G.vertices.card + 3 * G.edgeCount := by
  simp only [kosarajuLinear, transposeWithCost_result, transposeWithCost_cost_eq,
    kosarajuPasses_cost_eq, edgeCount_transpose]
  omega

end CLRS.Chapter22.Graph
