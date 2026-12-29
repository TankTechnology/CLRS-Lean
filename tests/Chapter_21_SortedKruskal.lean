import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.SortedKruskal

open CLRS.MST Finset StatefulKruskal

#assert_axioms CLRS.MST.StatefulKruskal.sortEdges_spec
#assert_axioms CLRS.MST.StatefulKruskal.runUnsorted_mst
#assert_axioms CLRS.MST.StatefulKruskal.runUnsorted_work

-- 0 is expensive, 1 and 2 are tied parallel edges, 4 is a loop.
-- The unused identifier 5 also crosses a cut and has zero weight.
private def g : FiniteGraph (Fin 3) (Fin 6) where
  src := ![0,0,0,1,0,0]
  dst := ![2,1,1,2,0,2]
  vertices := univ
  edges := {0,1,2,3,4}
  src_mem := by simp
  dst_mem := by simp

private def prices : Fin 6 → Nat := ![9,1,1,2,0,0]
private def input : List (Fin 6) := [0,2,1,3,4]

private theorem connected : g.Spans g.edges := by
  intro u _ v _
  have a := Graph.connected_of_mem_edge (G := g.toGraph) (A := g.edges) (e := 0) (by decide)
  have b := Graph.connected_of_mem_edge (G := g.toGraph) (A := g.edges) (e := 1) (by decide)
  have c := Graph.connected_of_mem_edge (G := g.toGraph) (A := g.edges) (e := 3) (by decide)
  fin_cases u <;> fin_cases v <;>
    first | exact Graph.connected_refl _ _ _ | exact a | exact b | exact c
          | exact Graph.connected_symm a | exact Graph.connected_symm b | exact Graph.connected_symm c

example : sortEdges prices input = ([4,2,1,3,0], 8) ∧
    (runUnsorted prices g.toGraph input).visits = 5 := by native_decide

example : g.IsMinimumSpanningTree prices {2,3} := by
  have h := runUnsorted_mst prices g input (by decide) connected
  rw [show (runUnsorted prices g.toGraph input).state.selected = ({2,3} : Finset (Fin 6))
    by native_decide] at h
  exact h

private def singletonGraph : FiniteGraph (Fin 1) (Fin 0) where
  src _ := 0
  dst _ := 0
  vertices := univ
  edges := ∅
  src_mem := by simp
  dst_mem := by simp

example : singletonGraph.IsMinimumSpanningTree (fun _ => 0)
    (runUnsorted (fun _ => 0) singletonGraph.toGraph []).state.selected ∧
    (runUnsorted (fun _ => 0) singletonGraph.toGraph []).work = 0 := by
  refine ⟨runUnsorted_mst _ _ _ (by simp [singletonGraph]) ?_, by native_decide⟩
  intro u _ v _
  rw [Subsingleton.elim u v]
  exact Graph.connected_refl _ _ _

example : (runUnsorted prices g.toGraph input).work ≤
    comparisonSortWork 5 + 5 + 18 * (5 + 3) * CLRS.Chapter21.Analysis.inverseAckermann 3 :=
  runUnsorted_work _ _ _
