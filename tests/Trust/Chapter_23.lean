import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_23

/-! # Chapter 23 flagship trust surface -/

#check CLRS.Chapter24.WeightedGraph.floydWarshall_isShortestDist
#check CLRS.Chapter24.WeightedGraph.johnsonAllPairsDist_correct
#check CLRS.Chapter24.WeightedGraph.johnsonCost_eq

#assert_axioms CLRS.Chapter24.WeightedGraph.floydWarshall_isShortestDist
#assert_axioms CLRS.Chapter24.WeightedGraph.johnsonAllPairsDist_correct
#assert_axioms CLRS.Chapter24.WeightedGraph.johnsonCost_eq

example (G : CLRS.Chapter24.WeightedGraph (Fin 3)) : G.floydWarshallCost = 27 := by
  simpa using CLRS.Chapter24.WeightedGraph.floydWarshall_O_cubed G

#assert_axioms CLRS.Chapter24.WeightedGraph.cycleFloydWarshall_negative_iff
#assert_axioms CLRS.Chapter24.WeightedGraph.detectsNegativeCycle_iff
#assert_axioms CLRS.Chapter24.MatrixExecution.floyd_read
#assert_axioms CLRS.Chapter24.MatrixExecution.square_read
#assert_axioms CLRS.Chapter24.MatrixExecution.diagonalScan_negative_iff
#assert_axioms CLRS.Chapter24.MatrixExecution.fasterOn_visits_eq_budget
#assert_axioms CLRS.Chapter24.MatrixExecution.cycleFloydOn_visits_eq_budget

#assert_axioms CLRS.Chapter24.JohnsonExecution.johnsonStored_read
#assert_axioms CLRS.Chapter24.JohnsonExecution.johnsonStored_correct
#assert_axioms CLRS.Chapter24.JohnsonExecution.johnsonStored_work_le_polynomial
#assert_axioms CLRS.Chapter24.JohnsonExecution.johnsonStored_row

#assert_axioms CLRS.Chapter24.WeightedGraph.johnson_bellmanFord_eq_none_iff
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_eq_none_iff
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_success_spec
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_read
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_eq
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_le
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnsonBudget_le

example {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows) :
    (G.sparseJohnson rows).1 = none ↔ ¬ G.NoNegCycle :=
  CLRS.Chapter24.WeightedGraph.sparseJohnson_eq_none_iff G rows
