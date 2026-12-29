import CLRSLean.FourthEdition.Chapter_22.Section_22_2_SSSP_In_DAGs.Counted

open CLRS.Chapter24 WeightedGraph

namespace CountedDAGTests

/-- Vertex 2 is isolated. Vertex 1 is reached by a negative edge from 0. -/
def graph : WeightedGraph (Fin 3) where
  edges := {(0,1)}
  w _ _ := -2

def rows : graph.SparseRows where
  data := #v[[1], [], []]
  mem := by decide
  nodup := by decide

private theorem order₁ : graph.IsTopoOrder [0, 1, 2] := by
  unfold IsTopoOrder Adj
  decide

private theorem order₂ : graph.IsTopoOrder [2, 0, 1] := by
  unfold IsTopoOrder Adj
  decide

example : graph.dagRelax 0 [2, 0, 1] = graph.dagRelax 0 [0, 1, 2] :=
  (graph.countedDAG_eq_of_topo rows 0 order₂).symm.trans
    (graph.countedDAG_eq_of_topo rows 0 order₁)

example : (graph.countedDAG rows 0).dist 1 = ((-2 : ℝ) : WithTop ℝ) := by
  rw [graph.countedDAG_eq_of_topo rows 0 order₁]
  simp +decide [dagRelax, relaxFrom, graph]

example : (graph.countedDAG rows 0).dist 2 = ⊤ := by
  rw [graph.countedDAG_eq_of_topo rows 0 order₂]
  simp +decide

example : (graph.countedDAG rows 2).dist 1 = ⊤ := by
  rw [graph.countedDAG_eq_of_topo rows 2 order₁]
  simp +decide

example : graph.IsTopoOrder (graph.countedDAG rows 2).order :=
  (graph.countedDAG_correct rows (graph.isAcyclic_of_isTopoOrder order₂) 2).1

example : (graph.countedDAG rows 2).work = 15 := by
  rw [graph.countedDAG_work]
  decide

/-- A self-loop violates the theorem's premise. The pass is not a cycle test. -/
def loop : WeightedGraph (Fin 1) where
  edges := {(0,0)}
  w _ _ := 0

def loopRows : loop.SparseRows where
  data := #v[[0]]
  mem := by decide
  nodup := by decide

example : ¬ loopRows.unweighted.IsDAG := by
  rw [loopRows.unweighted_isDAG]
  exact fun h => h 0 (.single (show loop.Adj 0 0 from Finset.mem_singleton_self _))

end CountedDAGTests
