import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_23

/-! # Chapter 23 flagship trust surface -/

#check CLRS.Chapter24.WeightedGraph.floydWarshall_isShortestDist
#check CLRS.Chapter24.WeightedGraph.johnsonAllPairsDist_correct
#check CLRS.Chapter24.WeightedGraph.johnsonCost_eq

#assert_axioms CLRS.Chapter24.WeightedGraph.floydWarshall_isShortestDist
#assert_axioms CLRS.Chapter24.WeightedGraph.johnsonAllPairsDist_eq_johnsonDist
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

#assert_axioms CLRS.Chapter24.WeightedGraph.johnsonAugmented_bellmanFord_edgeVisits
#assert_axioms CLRS.Chapter24.WeightedGraph.johnson_bellmanFord_eq_none_iff
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_eq_none_iff
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_success_spec
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_read
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_eq
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_le
#assert_axioms CLRS.Chapter24.WeightedGraph.sparseJohnsonBudget_le

example {V : Type} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V)
    (hNC : G.NoNegCycle) (u v : V) :
    G.johnsonAllPairsDist hNC u v = G.johnsonDist hNC u v :=
  CLRS.Chapter24.WeightedGraph.johnsonAllPairsDist_eq_johnsonDist G hNC u v

example {V : Type} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V) :
    (G.johnsonAugmentedGraph.bellmanFordWithCost none).2 =
      (Fintype.card V + 1) * (Fintype.card V + G.edges.card) :=
  CLRS.Chapter24.WeightedGraph.johnsonAugmented_bellmanFord_edgeVisits G

example {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows) :
    (G.sparseJohnson rows).1 = none ↔ ¬ G.NoNegCycle :=
  CLRS.Chapter24.WeightedGraph.sparseJohnson_eq_none_iff G rows

#assert_axioms CLRS.Chapter24.WeightedGraph.fwReconstructPath_of_unreachable

universe u

-- §23.1 Shortest paths and matrix multiplication
open CLRS.Chapter24 in
example {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ≃ Fin n)
    (G : WeightedGraph V) :
    (MatrixExecution.fasterOn e G).visits = G.fasterAPSPCost :=
  CLRS.Chapter24.MatrixExecution.fasterOn_visits_eq_budget e G

#assert_axioms CLRS.Chapter24.MatrixExecution.fasterOn_shortest
open CLRS.Chapter24 in
example {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ≃ Fin n)
    (G : WeightedGraph V) :
    G.NoNegCycle →
      ∀ (i j : V),
        G.IsShortestDist i j
          (MatrixExecution.read
            (MatrixExecution.fasterOn e G).table (e i) (e j)) :=
  CLRS.Chapter24.MatrixExecution.fasterOn_shortest e G

-- §23.2 The Floyd–Warshall algorithm
open CLRS.Chapter24 in
example {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ≃ Fin n)
    (G : WeightedGraph V) :
    (MatrixExecution.diagonalScan n
            (MatrixExecution.cycleFloydOn e G).table).1 <
        0 ↔
      ¬G.NoNegCycle :=
  CLRS.Chapter24.MatrixExecution.diagonalScan_negative_iff e G

#assert_axioms CLRS.Chapter24.MatrixExecution.cycleFloydOn_shortest
open CLRS.Chapter24 in
example {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (e : V ≃ Fin n)
    (G : WeightedGraph V) :
    G.NoNegCycle →
      ∀ (i j : V),
        G.IsShortestDist i j
          (MatrixExecution.read
            (MatrixExecution.cycleFloydOn e G).table (e i) (e j)) :=
  CLRS.Chapter24.MatrixExecution.cycleFloydOn_shortest e G

universe depthU1

-- §23.3
example :
    ∀ {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows),
      (G.sparseJohnson rows).2 ≤ CLRS.Chapter24.WeightedGraph.sparseJohnsonBudget n G.edges.card :=
  CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_le

-- §23.3
example :
    ∀ {n : ℕ} (G : CLRS.Chapter24.WeightedGraph (Fin n)) (rows : G.SparseRows)
      {result : CLRS.Chapter24.WeightedGraph.SparseJohnson.Matrix n},
      (G.sparseJohnson rows).1 = Option.some result →
        G.NoNegCycle ∧ ∀ (s v : Fin n), G.IsShortestDist s v result[↑s][↑v] :=
  CLRS.Chapter24.WeightedGraph.sparseJohnson_success_spec

-- §23.2
#assert_axioms CLRS.Chapter24.WeightedGraph.reconstructPathFuel_weight_eq
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V),
      G.NoNegCycle →
        ∀ (fuel : ℕ) (i j : V),
          CLRS.Chapter24.WeightedGraph.reconstructPathFuel G.floydWarshallPi fuel i j ≠ [] →
            ↑(CLRS.Chapter24.WeightedGraph.walkWeight G.w
                  (CLRS.Chapter24.WeightedGraph.reconstructPathFuel G.floydWarshallPi fuel i j)) =
              G.floydWarshall i j :=
  CLRS.Chapter24.WeightedGraph.reconstructPathFuel_weight_eq

-- §23.2
#assert_axioms CLRS.Chapter24.WeightedGraph.transitiveClosure_iff_exists_walk
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V),
      G.NoNegCycle → ∀ (i j : V), G.transitiveClosure i j = Bool.true ↔ ∃ p, G.IsWalkFrom i j p :=
  CLRS.Chapter24.WeightedGraph.transitiveClosure_iff_exists_walk

-- §23.3
#assert_axioms CLRS.Chapter24.WeightedGraph.johnsonPotential_triangle
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V)
      (hNC : G.NoNegCycle) (u v : V),
      (u, v) ∈ G.edges → G.johnsonPotential hNC v ≤ G.johnsonPotential hNC u + G.w u v :=
  CLRS.Chapter24.WeightedGraph.johnsonPotential_triangle

-- §23.2
#assert_axioms CLRS.Chapter24.WeightedGraph.fwReconstructPath_spec
example :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : CLRS.Chapter24.WeightedGraph V),
      G.NoNegCycle →
        ∀ (i j : V),
          (∃ p, G.IsWalkFrom i j p) →
            G.IsWalkFrom i j (G.fwReconstructPath i j) ∧
              ↑(CLRS.Chapter24.WeightedGraph.walkWeight G.w (G.fwReconstructPath i j)) = G.floydWarshall i j :=
  CLRS.Chapter24.WeightedGraph.fwReconstructPath_spec
