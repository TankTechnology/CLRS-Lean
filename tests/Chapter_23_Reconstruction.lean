import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_23.Section_23_2_Floyd_Warshall.Reconstruction
import CLRSLean.FourthEdition.Chapter_22.Section_22_4_Difference_Constraints

open CLRS.Chapter24 WeightedGraph

#assert_axioms CLRS.Chapter24.WeightedGraph.fwReconstructPath_complete
#assert_axioms CLRS.Chapter24.WeightedGraph.fwReconstructPath_spec

-- The two routes through 1 and 2 are tied. Their middle vertices form a
-- zero-weight cycle, and either route starts with a negative edge.
private def potential (i : Fin 4) : ℝ := if i = 0 then 0 else -1

private def tiedRoutes : WeightedGraph (Fin 4) where
  edges := {(0,1),(0,2),(1,2),(2,1),(1,3),(2,3)}
  w i j := potential j - potential i

private theorem noNeg : tiedRoutes.NoNegCycle := by
  intro i p hp
  have h := tiedRoutes.le_add_walkWeight_of_potential potential
    (by intro x y _; simp [tiedRoutes]) i i p hp
  linarith

example : tiedRoutes.IsWalkFrom 0 3 (tiedRoutes.fwReconstructPath 0 3) ∧
    walkWeight tiedRoutes.w (tiedRoutes.fwReconstructPath 0 3) = -1 := by
  have hw : tiedRoutes.IsWalkFrom 0 3 [0,1,3] := ⟨by simp [Adj,tiedRoutes],rfl,rfl⟩
  obtain ⟨hp, he⟩ := tiedRoutes.fwReconstructPath_spec noNeg 0 3 ⟨_, hw⟩
  have hu := (he.le.trans (tiedRoutes.floydWarshall_le_walk noNeg _ _ _ hw))
  have hl := tiedRoutes.le_add_walkWeight_of_potential potential
    (by intro x y _; simp [tiedRoutes]) _ _ _ hp
  refine ⟨hp, le_antisymm ?_ ?_⟩
  · simpa [walkWeight, tiedRoutes, potential] using WithTop.coe_le_coe.mp hu
  · simpa [potential] using hl

example : tiedRoutes.fwReconstructPath 2 2 = [2] :=
  reconstructPathFuel_ne_nil _ _ _ _ (by simp) rfl

example : tiedRoutes.fwReconstructPath 3 0 = [] := by
  by_contra h
  obtain ⟨p,hp⟩ := (tiedRoutes.fwReconstructPath_complete noNeg 3 0).mp h
  cases p with
  | nil => simpa using hp.head
  | cons i t =>
    have hi : i = 3 := by simpa using hp.head
    subst i
    cases t with
    | nil => simpa using hp.last
    | cons j t =>
      have hb := hp.chain.rel_head
      simp [Adj,tiedRoutes] at hb
