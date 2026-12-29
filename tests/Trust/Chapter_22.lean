import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_22

/-! # Chapter 22 flagship trust surface -/

#check CLRS.Chapter24.WeightedGraph.relaxDist_isShortestDist
#check CLRS.Chapter24.WeightedGraph.bellmanFordWork_le
#check CLRS.Chapter24.WeightedGraph.dijkstraLoop_correct

#assert_axioms CLRS.Chapter24.WeightedGraph.relaxDist_isShortestDist
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordWork_le
#assert_axioms CLRS.Chapter24.WeightedGraph.IsShortestDist.le_add_edge
#assert_axioms CLRS.Chapter24.WeightedGraph.dijkstraSettle_invariant
#assert_axioms CLRS.Chapter24.WeightedGraph.dijkstraLoop_correct

example : CLRS.Chapter24.WeightedGraph.dijkstraWork 4 5 = 27 := by
  decide

#check CLRS.Chapter24.WeightedGraph.shortestPathTree_correct
#assert_axioms CLRS.Chapter24.WeightedGraph.shortestPathTree_correct
#assert_axioms CLRS.Chapter24.WeightedGraph.shortestPathTree_acyclic
#assert_axioms CLRS.Chapter24.WeightedGraph.tightGraph_reachable_iff

#assert_axioms CLRS.Chapter24.WeightedGraph.BellmanFord.rounds_distances
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordWithCost_edgeVisits
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFord_eq_none_iff
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFord_eq_some_iff
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFord_eq_none_iff_of_reaches_all
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordPaths_spec
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFord_success_spec

#assert_axioms CLRS.Chapter24.WeightedGraph.sparseDijkstra_correct
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseDijkstra_cost_le

example {V : Type} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V) (s : V) :
    G.bellmanFord s = none ↔ G.ReachableNegativeCycle s :=
  CLRS.Chapter24.WeightedGraph.bellmanFord_eq_none_iff G s

example {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows)
    (hnn : G.Nonneg) (s v : Fin n) :
    G.IsShortestDist s v ((G.sparseDijkstra rows s).1 v) :=
  CLRS.Chapter24.WeightedGraph.sparseDijkstra_correct G rows hnn s v
