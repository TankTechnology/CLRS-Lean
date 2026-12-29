import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_21

/-! # Chapter 21 flagship trust surface -/

#check CLRS.MST.safe_edge_of_lightest_crossing
#check CLRS.MST.FiniteGraph.kruskal_minimum_spanning_tree_of_sorted_complete_exact_component_empty
#check CLRS.MST.FiniteGraph.prim_minimum_spanning_tree

#assert_axioms CLRS.MST.safe_edge_of_lightest_crossing
#assert_axioms CLRS.MST.FiniteGraph.kruskal_minimum_spanning_tree_of_sorted_complete_exact_component_empty
#assert_axioms CLRS.MST.FiniteGraph.prim_minimum_spanning_tree

example : CLRS.MST.kruskal (fun _ _ => true) [1, 2] ∅ = ({1, 2} : Finset Nat) := by
  decide

#assert_axioms CLRS.MST.ExecutablePrim.frontierRun_minimum_spanning_tree_of_card
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.execute_minimum_spanning_tree
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.execute_cost_bound
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.execute_edgeVisits_le
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.execute_extracts_le
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.Invariant.advance_minimum

#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_correct
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_minimum_spanning_tree
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_cost_le

open CLRS.MST CLRS.MST.ExecutablePrim.ArrayPrim in
example {n : ℕ} {E : Type} [LinearOrder E] {G : FiniteGraph (Fin n) E}
    (adj : Adjacency G) (w : E → Nat) (root : Fin n) :
    (Indexed.execute adj w root).2 ≤ (2*n + 2*G.edges.card) * (Nat.clog 2 n + 2) :=
  CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_cost_le adj w root

-- §21.1 Growing a minimum spanning tree
open CLRS.MST in
example {V E : Type} [DecidableEq E] {G : CLRS.MST.Graph V E} {P : Problem E}
    {w : E → ℕ} {A : Finset E} {S : Finset V} {e : E} :
    CutCertificate G P w A S e → SafeEdge P w A e :=
  CLRS.MST.safe_edge_of_lightest_crossing

-- §21.2
example :
    ∀ {n : ℕ} {E : Type} [LinearOrder E] {G : CLRS.MST.FiniteGraph (Fin n) E}
      (adj : CLRS.MST.ExecutablePrim.ArrayPrim.Adjacency G) (C : CLRS.MST.ComponentOracle G.toGraph) (w : E → ℕ)
      (root : Fin n),
      CLRS.MST.ExactComponentOracle G.toGraph C →
        (∀ (A : Finset E) (f : E), G.Crosses (C.component A root) f → f ∈ G.edges) →
          root ∈ G.vertices →
            G.Spans G.edges →
              G.IsMinimumSpanningTree w
                (CLRS.MST.prim (CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute adj w root).1 ∅) :=
  CLRS.MST.ExecutablePrim.ArrayPrim.Indexed.execute_minimum_spanning_tree

-- §21.2
#assert_axioms CLRS.MST.FiniteGraph.exists_crossing_exchangePath_of_spanningTree
example :
    ∀ {V E : Type} [DecidableEq V] [DecidableEq E] (G : CLRS.MST.FiniteGraph V E) {T : Finset E}
      {S : Finset V} {e : E},
      G.IsSpanningTree T → e ∈ G.edges → G.Crosses S e → ∃ f ∈ T, G.Crosses S f ∧ G.ExchangePath T e f :=
  CLRS.MST.FiniteGraph.exists_crossing_exchangePath_of_spanningTree

-- §21.2
#assert_axioms CLRS.MST.FiniteGraph.kruskal_spanning_tree_of_complete_exact_component
example :
    ∀ {V E : Type} [DecidableEq V] [DecidableEq E] (G : CLRS.MST.FiniteGraph V E)
      (C : CLRS.MST.ComponentOracle G.toGraph),
      CLRS.MST.ExactComponentOracle G.toGraph C →
        ∀ (edges : List E) {A : Finset E},
          A ⊆ G.edges →
            (∀ e ∈ edges, e ∈ G.edges) →
              (∀ e ∈ G.edges, e ∈ edges) →
                G.Spans G.edges →
                  G.IsForest A →
                    G.IsSpanningTree (CLRS.MST.kruskal (CLRS.MST.acceptByComponent G.toGraph C) edges A) :=
  CLRS.MST.FiniteGraph.kruskal_spanning_tree_of_complete_exact_component

-- §21.2
#assert_axioms CLRS.MST.StatefulKruskal.accepts_eq_true_iff_not_connected
example :
    ∀ {n : ℕ} {E : Type} [DecidableEq E] {G : CLRS.MST.Graph (Fin n) E}
      {s : CLRS.MST.StatefulKruskal.State n E},
      CLRS.MST.StatefulKruskal.Valid G s →
        ∀ (e : E),
          CLRS.MST.StatefulKruskal.accepts s G e = Bool.true ↔ ¬G.ConnectedIn s.selected (G.src e) (G.dst e) :=
  CLRS.MST.StatefulKruskal.accepts_eq_true_iff_not_connected

-- §21.2
#assert_axioms CLRS.MST.StatefulKruskal.scan_initial_cost_le_inverseAckermann
example :
    ∀ {n : ℕ} {E : Type} [DecidableEq E] (G : CLRS.MST.Graph (Fin n) E) (edges : List E),
      (CLRS.MST.StatefulKruskal.scan G edges (CLRS.MST.StatefulKruskal.initial n E)).cost ≤
        18 * (edges.length + n) * CLRS.Chapter21.Analysis.inverseAckermann n :=
  CLRS.MST.StatefulKruskal.scan_initial_cost_le_inverseAckermann

-- §21.2
#assert_axioms CLRS.MST.StatefulKruskal.runUnsorted_mst
example :
    ∀ {E : Type} (w : E → ℕ) {n : ℕ} [DecidableEq E] (G : CLRS.MST.FiniteGraph (Fin n) E) (edges : List E),
      (∀ (e : E), e ∈ edges ↔ e ∈ G.edges) →
        G.Spans G.edges →
          G.IsMinimumSpanningTree w (CLRS.MST.StatefulKruskal.runUnsorted w G.toGraph edges).state.selected :=
  CLRS.MST.StatefulKruskal.runUnsorted_mst

-- §21.2
#assert_axioms CLRS.MST.StatefulKruskal.runUnsorted_work
example :
    ∀ {E : Type} (w : E → ℕ) {n : ℕ} [DecidableEq E] (G : CLRS.MST.Graph (Fin n) E) (edges : List E),
      (CLRS.MST.StatefulKruskal.runUnsorted w G edges).work ≤
        CLRS.MST.StatefulKruskal.comparisonSortWork edges.length + edges.length +
          18 * (edges.length + n) * CLRS.Chapter21.Analysis.inverseAckermann n :=
  CLRS.MST.StatefulKruskal.runUnsorted_work
