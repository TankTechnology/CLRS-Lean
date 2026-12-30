import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_14
import CLRSLean.FourthEdition.Chapter_15
import CLRSLean.FourthEdition.Chapter_21
import CLRSLean.FourthEdition.Chapter_33

/-! # Dynamic programming, greedy optimization and a finite Lloyd run

Optimization objectives are distinct from costs incurred while computing them.
-/

namespace ExperimentCatalog.Optimization

#assert_axioms CLRS.Chapter15.RodExecution.execute_entry
#assert_axioms CLRS.Chapter15.RodExecution.execute_candidates

example : let r := CLRS.Chapter15.RodExecution.execute (fun _ => 3) 4
    r.array = #[0, 3, 6, 9, 12] ∧ r.candidates = 10 := by decide

#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_cost
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits_closed

private def dims (i : Nat) := ([30, 35, 15, 5, 10, 20, 25][i]?).getD 1

example : let r := CLRS.Chapter15.MatrixChainExecution.execute dims 5
    (CLRS.Chapter15.DPExecution.get r.rows 5 0).cost = 15125 ∧
    r.cellWrites = 21 ∧ r.candidateVisits = 35 := by decide

#assert_axioms CLRS.Chapter15.LCSTabulation.execute_row
#assert_axioms CLRS.Chapter15.LCSTabulation.execute_cells

example : let r := CLRS.Chapter15.LCSTabulation.execute ([1, 2, 3, 4] : List Nat) [2, 4, 3]
    r.values.headD 0 = 2 ∧ r.cells = 20 := by decide

#assert_axioms CLRS.Chapter15.OBST.Execution.execute_cost
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_candidateVisits_closed

private def hits (i : Nat) := ([0, 15, 10, 5, 10, 20][i]?).getD 0
private def misses (i : Nat) := ([5, 10, 5, 5, 5, 10][i]?).getD 0

example : let r := CLRS.Chapter15.OBST.Execution.execute hits misses 5
    (CLRS.Chapter15.DPExecution.get r.rows 5 0).cost = 275 ∧
    r.cellWrites = 21 ∧ r.candidateVisits = 35 := by decide

#assert_axioms CLRS.ActivitySelection.greedySelectIterativeCost_result
#assert_axioms CLRS.ActivitySelection.greedySelectIterative_maxCardinality
#assert_axioms CLRS.ActivitySelection.greedySelectIterativeCost_steps

example : CLRS.ActivitySelection.greedySelectIterativeCost [⟨0, 2⟩, ⟨1, 2⟩, ⟨2, 3⟩] =
    ([⟨0, 2⟩, ⟨2, 3⟩], 3) := by decide

#assert_axioms CLRS.HuffmanV2.heapHuffmanOfFreqs_correct
#assert_axioms CLRS.HuffmanV2.heapHuffmanOfFreqs_work_le_nlogn

example : let r := CLRS.HuffmanV2.heapHuffmanOfFreqsWithCost [(0, 5), (1, 5), (2, 7)]
    CLRS.HuffmanV2.textbookCost r.value = 27 ∧ r.work = 7 := by native_decide

#assert_axioms CLRS.Caching.Belady.IndexedEviction.execute_optimal
#assert_axioms CLRS.Caching.Belady.IndexedEviction.execute_correct

example : let r := CLRS.Caching.Belady.IndexedEviction.execute 2 [8, 3, 8, 1]
    r.result.misses = 3 ∧ r.states = [{8}, {8, 3}, {8, 3}, {8, 1}] ∧
    r.preprocessOps = 8 ∧ r.priorityOps = 7 := by native_decide

section MST
open CLRS.MST

-- The same graph and costs for both MST algorithms. Edge 0 must be rejected.
private def triangle : FiniteGraph (Fin 3) (Fin 3) where
  src := ![0, 0, 2]
  dst := ![1, 2, 1]
  vertices := Finset.univ
  edges := Finset.univ
  src_mem := by simp
  dst_mem := by simp

private def rows : ExecutablePrim.ArrayPrim.Adjacency triangle where
  rows := #v[[(1, 0), (2, 1)], [(0, 0), (2, 2)], [(0, 1), (1, 2)]]
  represents := by intro u; fin_cases u <;> native_decide

private def weights : Fin 3 → Nat := ![10, 1, 2]

#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_minimum_spanning_tree
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_cost_le

example : CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute rows weights 0 =
    ([1, 2], 39) := by decide

#assert_axioms CLRS.MST.StatefulKruskal.runUnsorted_mst
#assert_axioms CLRS.MST.StatefulKruskal.runUnsorted_work

example : let r := CLRS.MST.StatefulKruskal.runUnsorted weights triangle.toGraph [0, 1, 2]
    r.state.selected = {1, 2} ∧ r.visits = 3 ∧ r.comparisons = 3 := by native_decide
end MST

#assert_axioms CLRS.KMeans.Rational.run_cost_le

private def initial : CLRS.KMeans.Clustering 3 2 ℚ := ⟨fun _ => 1, ![0, 2]⟩
private def points : Fin 3 → ℚ := ![1, 1, 0]

-- Exact arithmetic with a tie and an empty cluster.
example : let r := CLRS.KMeans.Rational.run points (by decide) initial 1
    r.assign 0 = 0 ∧ r.centroid 0 = 2/3 ∧ r.centroid 1 = 0 := by native_decide

end ExperimentCatalog.Optimization
