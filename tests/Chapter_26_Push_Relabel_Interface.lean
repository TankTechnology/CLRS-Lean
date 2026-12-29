import CLRSLean.Chapter_26

/-!
# Chapter 26 Push-Relabel Interface Test

Verifies the public declarations of the §26.4 push-relabel formalization.
-/

-- Preflow model
#check CLRS.Chapter26.Preflow
#check CLRS.Chapter26.Preflow.excess
#check CLRS.Chapter26.Preflow.isOverflowing
#check CLRS.Chapter26.Preflow.residualCapacity
#check CLRS.Chapter26.Preflow.residualEdge
#check CLRS.Chapter26.Preflow.hasAugmentingPath
#check CLRS.Chapter26.Preflow.toFlow

-- Height functions and admissible edges
#check CLRS.Chapter26.IsValidHeight
#check CLRS.Chapter26.admissibleEdge

-- Operations
#check CLRS.Chapter26.pushBy
#check CLRS.Chapter26.push
#check CLRS.Chapter26.relabel
#check CLRS.Chapter26.pushBy_validHeight
#check CLRS.Chapter26.relabel_validHeight

open CLRS.Chapter26 in
example {V : Type*} [Fintype V] [DecidableEq V] {G : FlowNetwork V}
    (φ : Preflow V G) (h : V → ℕ) (hv : IsValidHeight φ h)
    (u v : V) (hu : u ≠ G.s) (ha : admissibleEdge φ h u v) :
    IsValidHeight (push φ u v hu ha.1) h :=
  pushBy_validHeight φ h hv u v (residualEdge_ne φ ha.1) _
    (le_min (φ.hexcess_nonneg u hu) (le_of_lt ha.1)) (min_le_left _ _) (min_le_right _ _) ha.2

-- Height bound
#check CLRS.Chapter26.exists_residualEdge_of_overflowing
#check CLRS.Chapter26.exists_residualPath_to_source_of_overflowing
#check CLRS.Chapter26.height_le_of_overflowing

-- Correctness
#check CLRS.Chapter26.maximal_of_no_overflow
