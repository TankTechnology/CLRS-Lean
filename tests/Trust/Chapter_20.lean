import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_20

/-! # Chapter 20 flagship trust surface -/

#check CLRS.Chapter22.Graph.isCycle_singleton_iff
#check CLRS.Chapter22.Graph.isDAG_iff_no_cycle
#check CLRS.Chapter22.Graph.bfsState_correct
#check CLRS.Chapter22.Graph.bfsStateWithCost_cost_le
#check CLRS.Chapter22.Graph.dfsWithCost_cost_eq
#check CLRS.Chapter22.Graph.dfsWithCost_cost_le
#check CLRS.Chapter22.Graph.dfsTopologicalSort_isTopologicalOrder
#check CLRS.Chapter22.Graph.kosarajuComponents_isSCCPartition
#check CLRS.Chapter22.Graph.dfsFromListCollectWithFilterCost_result
#check CLRS.Chapter22.Graph.dfsFromListCollectWithFilterCost_balance
#check CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_result
#check CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_eq
#check CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_le_sq
#check CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_eq_sq_of_no_edges

#assert_axioms CLRS.Chapter22.Graph.isCycle_singleton_iff
#assert_axioms CLRS.Chapter22.Graph.reachable_of_isWalkFromTo
#assert_axioms CLRS.Chapter22.Graph.exists_isPath_of_reachable
#assert_axioms CLRS.Chapter22.Graph.transGen_self_iff_exists_cycle
#assert_axioms CLRS.Chapter22.Graph.isDAG_iff_no_cycle
#assert_axioms CLRS.Chapter22.Graph.bfsState_correct
#assert_axioms CLRS.Chapter22.Graph.bfsStateWithCost_cost_le
#assert_axioms CLRS.Chapter22.Graph.dfsWithCost_cost_eq
#assert_axioms CLRS.Chapter22.Graph.dfsWithCost_cost_le
#assert_axioms CLRS.Chapter22.Graph.dfsTopologicalSort_isTopologicalOrder
#assert_axioms CLRS.Chapter22.Graph.kosarajuComponents_isSCCPartition
#assert_axioms CLRS.Chapter22.Graph.dfsFromListCollectWithFilterCost_result
#assert_axioms CLRS.Chapter22.Graph.dfsFromListCollectWithFilterCost_balance
#assert_axioms CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_result
#assert_axioms CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_eq
#assert_axioms CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_le_sq
#assert_axioms CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_eq_sq_of_no_edges

example :
    let G : CLRS.Chapter22.Graph (Fin 2) :=
      { vertices := Finset.univ
        adj := fun v => if v = 0 then {1} else ∅
        adj_sub := by simp
        adj_outside := by simp }
    G.Adj 0 1 := by
  simp [CLRS.Chapter22.Graph.Adj]

open CLRS.Chapter22

example {V : Type} [DecidableEq V] (G : Graph V) (u : V) :
    G.IsCycle [u] u u ↔ G.Adj u u :=
  CLRS.Chapter22.Graph.isCycle_singleton_iff G u

example {V : Type} [DecidableEq V] (G : Graph V) :
    G.IsDAG ↔ ¬ ∃ p u v, G.IsCycle p u v :=
  CLRS.Chapter22.Graph.isDAG_iff_no_cycle G

example :
    let G : Graph Unit :=
      { vertices := Finset.univ
        adj := fun _ => {()}
        adj_sub := by simp
        adj_outside := by simp }
    G.IsCycle [()] () () ∧ ¬G.IsDAG := by
  intro G
  have hc : G.IsCycle [()] () () :=
    (G.isCycle_singleton_iff ()).mpr (by simp [G, CLRS.Chapter22.Graph.Adj])
  exact ⟨hc, fun h => (G.isDAG_iff_no_cycle.mp h) ⟨[()], (), (), hc⟩⟩

example :
    let G : Graph (Fin 2) :=
      { vertices := Finset.univ
        adj := fun v => if v = 0 then {1} else {0}
        adj_sub := by simp
        adj_outside := by simp }
    ¬G.IsCycle [0] 0 0 ∧ G.IsCycle [0, 1] 0 1 ∧ ¬G.IsDAG := by
  intro G
  have hc : G.IsCycle [0, 1] 0 1 :=
    ⟨⟨G.isWalk_pair (by simp [G]) (by simp [G, CLRS.Chapter22.Graph.Adj]), by simp⟩,
      rfl, rfl, by simp [G, CLRS.Chapter22.Graph.Adj]⟩
  refine ⟨?_, hc, fun h => (G.isDAG_iff_no_cycle.mp h) ⟨[0, 1], 0, 1, hc⟩⟩
  rw [G.isCycle_singleton_iff]
  simp [G, CLRS.Chapter22.Graph.Adj]

example {V : Type} [DecidableEq V] (G : Graph V) :
    G.kosarajuComponentsWithFilterCost.1 = G.kosarajuComponents :=
  CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_result G

example {V : Type} [DecidableEq V] (G : Graph V) :
    G.kosarajuComponentsWithFilterCost.2 = G.vertices.card * G.kosarajuComponents.length :=
  CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_eq G

-- Every isolated vertex starts a new tree and a fresh full-vertex scan.
example (n : Nat) :
    let G : Graph (Fin n) :=
      { vertices := Finset.univ
        adj := fun _ => ∅
        adj_sub := by simp
        adj_outside := by simp }
    G.kosarajuComponentsWithFilterCost.2 = n ^ 2 := by
  intro G
  have hempty : ∀ u v, ¬ G.Adj u v := by simp [G, CLRS.Chapter22.Graph.Adj]
  rw [G.kosarajuComponentsWithFilterCost_cost_eq_sq_of_no_edges hempty]
  simp [G]
