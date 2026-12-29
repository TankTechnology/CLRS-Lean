import CLRSLean.FourthEdition.Chapter_22.Section_22_5_Shortest_Path_Properties
import CLRSLean.FourthEdition.Chapter_22.Section_22_4_Difference_Constraints
import CLRSLean.FourthEdition.Chapter_23.MatrixExecution.Reindex
import CLRSLean.Audit.Axioms

open CLRS.Chapter24 CLRS.Chapter24.MatrixExecution

noncomputable def sample : Fin 2 → Fin 2 → WithTop ℝ :=
  fun i j => if i = j then 0 else if i = 0 then 3 else 4

-- Empty matrices do not create cells or evaluate candidates.
example : (square (fun _ _ : Fin 0 => (⊤ : WithTop ℝ)) 4).writes = 0 := by simp
example : (floyd (fun _ _ : Fin 0 => (⊤ : WithTop ℝ)) []).visits = 0 := by simp
-- Initialization plus two actual completed tables: twelve writes, eight updates.
example : (floyd sample [0, 1]).writes = 12 := by simp
example : (floyd sample [0, 1]).visits = 8 := by simp
example : (square sample 2).writes = 12 := by simp
example : (square sample 2).visits = 16 := by simp

example : read (floyd sample [0, 1]).table (0 : Fin 2) 1 = 3 := by
  rw [floyd_read]
  norm_num [WeightedGraph.floydFrom, sample]

-- Asymmetric entries and nontrivial minimum selection are retained in stored cells.
example : read (multiply 2 (initialRun sample).table (initialRun sample).table)
    (1 : Fin 2) 0 = 4 := by
  rw [multiply_read]
  norm_num [WeightedGraph.minPlusMul, Fin.sum_univ_two, Finset.univ_fin2, initialRun_read, sample]

-- Enumeration need not be the identity: compare the actual indexed output to the original matrix.
example (e : Fin 2 ≃ Fin 2) :
    read (floydOn e sample [0, 1]).table (e 0) (e 1) = 3 := by
  rw [floydOn_read]
  norm_num [WeightedGraph.floydFrom, sample]

example (t : Stored) : (diagonalScan 2 t).2 = 2 := diagonalScan_visits _ _

#assert_axioms multiply_read
#assert_axioms multiply_visits
#assert_axioms floyd_read
#assert_axioms square_read
#assert_axioms cycleFloydOn_shortest
#assert_axioms diagonalScan_negative_iff
#assert_axioms fasterOn_shortest

namespace MatrixDistances

-- The detour costs 2 + (-1), whereas the direct edge costs 4.
private def net : WeightedGraph (Fin 3) where
  edges := {(0,1), (1,2), (0,2)}
  w u v := if u = 1 then -1 else if v = 1 then 2 else 4

private def d : Fin 3 → ℝ := fun i => if i = 0 then 0 else if i = 1 then 2 else 1

private lemma potential (u v) (h : (u,v) ∈ net.edges) : d v ≤ d u + net.w u v := by
  simp [net] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [net, d, Fin.ext_iff]

private lemma noCycle : net.NoNegCycle := by
  intro u c hc
  linarith [net.le_add_walkWeight_of_potential d potential u u c hc]

private lemma forward {x} (h : net.IsShortestDist 0 2 x) : x = 1 := by
  have hw : net.IsWalkFrom 0 2 [0, 1, 2] :=
    ⟨by simp [WeightedGraph.Adj, net], rfl, rfl⟩
  apply le_antisymm
  · have hh := h.1 _ hw
    norm_num [WeightedGraph.walkWeight, net, Fin.ext_iff] at hh
    exact hh
  · rcases h.2 with rfl | ⟨p,hp,rfl⟩
    · exact le_top
    · have hb := net.le_add_walkWeight_of_potential d potential 0 2 p hp
      change (1 : ℝ) ≤ 0 + _ at hb
      rw [zero_add] at hb
      exact_mod_cast hb

private lemma reverse {x} (h : net.IsShortestDist 2 0 x) : x = ⊤ := by
  rcases h.2 with ht | ⟨p,hp,_⟩
  · exact ht
  · have he := net.preds_nonempty_of_walk 2 0 (by decide) ⟨p,hp⟩
    have hempty : net.preds 0 = ∅ := by unfold WeightedGraph.preds; decide
    simp [hempty] at he

example : let e := Equiv.refl (Fin 3)
    WeightedGraph.numSquarings (V := Fin 3) = 1 ∧ (fasterOn e net).visits = 27 ∧
    read (fasterOn e net).table (0 : Fin 3) 2 = 1 ∧
    read (fasterOn e net).table (2 : Fin 3) 0 = ⊤ := by
  intro e
  refine ⟨by decide, ?_, forward (fasterOn_shortest e net noCycle 0 2),
    reverse (fasterOn_shortest e net noCycle 2 0)⟩
  rw [fasterOn_visits_eq_budget]
  unfold WeightedGraph.fasterAPSPCost WeightedGraph.minPlusMulCost
  decide

example : let e := Equiv.refl (Fin 3)
    read (cycleFloydOn e net).table (0 : Fin 3) 2 = 1 ∧
    read (cycleFloydOn e net).table (2 : Fin 3) 0 = ⊤ := by
  intro e
  exact ⟨forward (cycleFloydOn_shortest e net noCycle 0 2),
    reverse (cycleFloydOn_shortest e net noCycle 2 0)⟩

private def loopGraph (present : Bool) : WeightedGraph (Fin 1) :=
  ⟨if present then {(0,0)} else ∅, fun _ _ => -1⟩

example (present : Bool) :
    let scan := diagonalScan 1 (cycleFloydOn (Equiv.refl _) (loopGraph present)).table
    scan.2 = 1 ∧ (scan.1 < 0 ↔ present = true) := by
  dsimp only
  refine ⟨diagonalScan_visits _ _, ?_⟩
  rw [diagonalScan_negative_iff]
  cases present
  · have hn : (loopGraph false).NoNegCycle := by
      intro x p hp
      have h := (loopGraph false).le_add_walkWeight_of_potential (fun _ => 0)
        (by simp [loopGraph]) x x p hp
      simpa using h
    simp [hn]
  · have hw : (loopGraph true).IsWalkFrom 0 0 [0,0] :=
      ⟨by simp [WeightedGraph.Adj, loopGraph], rfl, rfl⟩
    refine ⟨fun _ => rfl, fun _ hn => ?_⟩
    have hh := hn 0 _ hw
    norm_num [WeightedGraph.walkWeight, loopGraph] at hh

end MatrixDistances
