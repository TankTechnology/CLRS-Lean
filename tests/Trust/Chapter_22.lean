import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_22

/-! # Chapter 22 flagship trust surface -/

#check CLRS.Chapter24.WeightedGraph.relaxDist_isShortestDist
#check CLRS.Chapter24.WeightedGraph.bellmanFordWork_le
#check CLRS.Chapter24.WeightedGraph.dijkstraLoop_correct

#assert_axioms CLRS.Chapter24.WeightedGraph.relaxDist_isShortestDist
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordWork_le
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
