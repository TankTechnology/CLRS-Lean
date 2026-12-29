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

#assert_axioms CLRS.Chapter24.WeightedGraph.SparseRows.unweighted_adj
#assert_axioms CLRS.Chapter24.WeightedGraph.SparseRows.unweighted_isDAG
#assert_axioms CLRS.Chapter24.WeightedGraph.SparseRows.finish_order
#assert_axioms CLRS.Chapter24.WeightedGraph.countedDAG_refines
#assert_axioms CLRS.Chapter24.WeightedGraph.countedDAG_correct
#assert_axioms CLRS.Chapter24.WeightedGraph.countedDAG_eq_of_topo
#assert_axioms CLRS.Chapter24.WeightedGraph.countedDAG_work

example {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows)
    (ha : G.IsAcyclic) (s : Fin n) :
    let r := G.countedDAG rows s
    G.IsTopoOrder r.order ∧ ∀ v, G.IsShortestDist s v (r.dist v) :=
  CLRS.Chapter24.WeightedGraph.countedDAG_correct G rows ha s

example {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows)
    (s : Fin n) : (G.countedDAG rows s).work = 4 * n + 2 * G.edges.card + 1 :=
  CLRS.Chapter24.WeightedGraph.countedDAG_work G rows s

universe u

-- §22.4 Difference constraints and shortest paths
#assert_axioms CLRS.Chapter24.WeightedGraph.DiffConstraintSystem.diffConstraint_feasible_iff_noNegCycle
open CLRS.Chapter24 in
example {I : Type u} [Fintype I] [DecidableEq I]
    (sys : WeightedGraph.DiffConstraintSystem I) :
    (∃ x, sys.IsFeasible x) ↔ sys.constraintGraph.NoNegCycle :=
  CLRS.Chapter24.WeightedGraph.DiffConstraintSystem.diffConstraint_feasible_iff_noNegCycle sys

-- §22.5 Proofs of shortest-paths properties
open CLRS.Chapter24 in
example {V : Type} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.NoNegCycle → ∀ (s : V), G.IsShortestPathPredecessorTree s (G.shortestPathTree s) :=
  CLRS.Chapter24.WeightedGraph.shortestPathTree_correct G

universe depthU1

-- §22.1
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V) {s : V}
      {d : V → WithTop ℝ},
      G.bellmanFord s = Option.some d →
        ∃ paths,
          G.bellmanFordPaths s = Option.some paths ∧
            ∀ (v : V),
              (paths v = Option.none ↔ d v = ⊤) ∧
                ∀ (p : List V),
                  paths v = Option.some p →
                    G.IsWalkFrom s v p ∧ p.Nodup ∧ ↑(CLRS.Chapter24.WeightedGraph.walkWeight G.w p) = d v :=
  CLRS.Chapter24.WeightedGraph.bellmanFordPaths_spec

-- §22.1
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V) (s : V),
      (G.bellmanFordWithCost s).2 = Fintype.card V * G.edges.card :=
  CLRS.Chapter24.WeightedGraph.bellmanFordWithCost_edgeVisits

-- §22.3
example :
    ∀ {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows) (s : Fin n),
      (G.sparseDijkstra rows s).2 ≤ CLRS.Chapter24.WeightedGraph.sparseDijkstraBudget n G.edges.card :=
  CLRS.Chapter24.WeightedGraph.sparseDijkstra_cost_le

-- §22.5
#assert_axioms CLRS.Chapter24.WeightedGraph.subpath_isShortest
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V),
      G.NoNegCycle →
        ∀ {s u v : V} {l₁ l₂ : List V},
          G.IsWalkFrom s u (l₁ ++ [u]) →
            G.IsWalkFrom u v (u :: l₂) →
              ↑(CLRS.Chapter24.WeightedGraph.walkWeight G.w (l₁ ++ u :: l₂)) = G.shortestDist s v →
                ↑(CLRS.Chapter24.WeightedGraph.walkWeight G.w (l₁ ++ [u])) = G.shortestDist s u :=
  CLRS.Chapter24.WeightedGraph.subpath_isShortest

-- §22.5
example :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V),
      G.NoNegCycle → ∀ (s v : V), (G.tightGraph s).Reachable s v ↔ ∃ p, G.IsWalkFrom s v p :=
  CLRS.Chapter24.WeightedGraph.tightGraph_reachable_iff

-- §22.1
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordCertified_spec
example :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V) (s : V),
      have r := G.bellmanFordCertified s;
      (match r.result with
        | Option.some _ => r.witness = Option.none ∧ r.probes = 0
        | Option.none =>
          ∃ w, r.witness = Option.some w ∧ CLRS.Chapter24.WeightedGraph.BellmanFord.Failure.Valid G s w) ∧
        2 * r.probes ≤ (Fintype.card V + 1) * Fintype.card V :=
  CLRS.Chapter24.WeightedGraph.bellmanFordCertified_spec

-- §22.1
#assert_axioms CLRS.Chapter24.WeightedGraph.bellmanFordCertified_failure
example :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V) (s : V),
      G.ReachableNegativeCycle s →
        ∃ w,
          (G.bellmanFordCertified s).witness = Option.some w ∧
            CLRS.Chapter24.WeightedGraph.BellmanFord.Failure.Valid G s w :=
  CLRS.Chapter24.WeightedGraph.bellmanFordCertified_failure
