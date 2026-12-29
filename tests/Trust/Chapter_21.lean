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
