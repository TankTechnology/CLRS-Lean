import CLRSLean.FourthEdition.Chapter_25

#check CLRS.Chapter26.Matching.matchedLeft
#check CLRS.Chapter26.Matching.matchedRight
#check CLRS.Chapter26.Matching.IsMatchedLeft
#check CLRS.Chapter26.Matching.IsMatchedRight
#check CLRS.Chapter26.Matching.IsUnmatchedLeft
#check CLRS.Chapter26.Matching.IsUnmatchedRight
#check CLRS.Chapter26.Matching.IsMaximum
#check CLRS.Chapter26.Matching.empty
#check CLRS.Chapter26.Matching.empty_size
#check CLRS.Chapter26.Matching.matchedLeft_card
#check CLRS.Chapter26.Matching.matchedRight_card
#check CLRS.Chapter26.Matching.mem_matchedLeft_iff
#check CLRS.Chapter26.Matching.mem_matchedRight_iff
#check CLRS.Chapter26.Matching.isUnmatchedLeft_iff_not_matched
#check CLRS.Chapter26.Matching.isUnmatchedRight_iff_not_matched
#check CLRS.Chapter26.Matching.mem_L_of_isMatchedLeft
#check CLRS.Chapter26.Matching.mem_R_of_isMatchedRight
#check CLRS.Chapter26.Matching.not_mem_R_of_mem_L
#check CLRS.Chapter26.Matching.not_mem_L_of_mem_R

#check CLRS.Matchings.altEdges
#check CLRS.Matchings.IsAugmentingPath
#check CLRS.Matchings.exists_augment_single
#check CLRS.Matchings.exists_swap
#check CLRS.Matchings.exists_augment
#check CLRS.Matchings.not_isMaximum_of_isAugmentingPath
#check CLRS.Matchings.exists_isChain_of_reflTransGen
#check CLRS.Matchings.exists_nodup_isChain
#check CLRS.Matchings.exists_nodup_path_of_reflTransGen
#check CLRS.Matchings.matchingToFlow_f_source
#check CLRS.Matchings.matchingToFlow_f_right
#check CLRS.Matchings.matchingToFlow_f_lr
#check CLRS.Matchings.matchingToFlow_residualEdge_source
#check CLRS.Matchings.matchingToFlow_residualEdge_inl_inl
#check CLRS.Matchings.matchingToFlow_residualEdge_right
#check CLRS.Matchings.matchingToFlow_not_residualEdge_source_inr
#check CLRS.Matchings.matchingToFlow_not_residualEdge_left_sink
#check CLRS.Matchings.matchingToFlow_not_residualEdge_right_source
#check CLRS.Matchings.translation_inner
#check CLRS.Matchings.augmentingPath_of_hasAugmentingPath
#check CLRS.Matchings.berge_maximum_iff_no_augmentingPath
#check CLRS.Matchings.flowMethod_finds_maximum_matching

#check CLRS.Matchings.PreferenceProfile
#check CLRS.Matchings.Pairing
#check CLRS.Matchings.Pairing.IsPerfect
#check CLRS.Matchings.Pairing.BlockingPair
#check CLRS.Matchings.Pairing.Stable
#check CLRS.StableMarriage.GSState
#check CLRS.StableMarriage.gs
#check CLRS.StableMarriage.gsLoopN_eq_gsLoop_of_ge
#check CLRS.StableMarriage.gsLoop_no_pending
#check CLRS.StableMarriage.gs_stable
#check CLRS.StableMarriage.stable_matching_exists

open CLRS.StableMarriage in
example {M W : Type*} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    (P : CLRS.Matchings.PreferenceProfile M W) (h : Fintype.card M = Fintype.card W) :
    ¬ hasPending (gsLoopN (Fintype.card M ^ 2) (init : GSState P)) := by
  rw [gsLoopN_eq_gsLoop_of_ge P _ _ (by simp [pendingCount, init, h, pow_two])]
  exact gsLoop_no_pending _

namespace MatchingBoundaries

open CLRS.Chapter26 CLRS.Matchings CLRS.StableMarriage

-- Both sides are nonempty, yet no left vertex can reach a right one.
private def isolated : BipartiteGraph Bool where
  L := {false}
  R := {true}
  h_disjoint := by decide
  h_cover := by decide
  E := ∅
  hE_subset := by simp

example : let r := costedMatchingRun isolated
    r.matching.IsMaximum ∧ r.matching.size = 0 ∧ r.flow.value = 0 := by
  have h := flowMethod_finds_maximum_matching_with_attached_cost isolated
  have he : (costedMatchingRun isolated).matching.edges = ∅ :=
    Finset.subset_empty.mp (costedMatchingRun isolated).matching.h_subset
  have h0 : (costedMatchingRun isolated).matching.size = 0 := by simp [Matching.size, he]
  refine ⟨h.1, h0, ?_⟩
  rw [h.2.2.2.1, h0, Nat.cast_zero]

-- Stability and proposer optimality are separate from perfectness.
example {M W : Type*} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    (P : PreferenceProfile M W) :
    Pairing.Stable P (gs P) ∧
    (∀ m w, (gs P).mPartner m = some w → ∀ v, validPartner P m v → ¬ P.mPrefers m v w) ∧
    (Fintype.card M = Fintype.card W → (gs P).IsPerfect) :=
  ⟨gs_stable P, gs_man_optimal P, gs_perfect P⟩

end MatchingBoundaries

namespace MatchingBoundaries
open CLRS.Matchings CLRS.StableMarriage

-- No bipartite edges remain, but the source and sink still have arcs.
example : flowArcCount isolated = 2 ∧
    (costedMatchingRun isolated).work ≤ 4 + matchingAttemptWorkBudget isolated := by
  refine ⟨by decide, ?_⟩
  have h := (flowMethod_finds_maximum_matching_with_attached_cost isolated).2.2.2.2.1
  simpa [show flowArcCount isolated = 2 by decide, show isolated.L.card = 1 by decide] using h

private def uneven : PreferenceProfile Bool Unit where
  mRank _ _ := 0
  wRank _ m := if m then 0 else 1
  h_mRank_injective := by intro _ _ _ _; rfl
  h_wRank_injective := by intro w; unfold Function.Injective; decide

-- Consistency forces an unmatched proposer on the larger side.
example : Pairing.Stable uneven (gs uneven) ∧ ∃ m, (gs uneven).mPartner m = none := by
  refine ⟨gs_stable uneven, ?_⟩
  cases h0 : (gs uneven).mPartner false with
  | none => exact ⟨false,h0⟩
  | some w =>
    cases h1 : (gs uneven).mPartner true with
    | none => exact ⟨true,h1⟩
    | some v =>
      have bad := ((gs uneven).h_consistency false w).mp h0
      rw [show w = v by rfl, ((gs uneven).h_consistency true v).mp h1] at bad
      cases bad

private def opposed : PreferenceProfile Bool Bool where
  mRank m w := if m = w then 0 else 1
  wRank w m := if m = w then 1 else 0
  h_mRank_injective := by unfold Function.Injective; decide
  h_wRank_injective := by unfold Function.Injective; decide

private def identityPair : Pairing Bool Bool :=
  ⟨some, some, by decide⟩

private def swappedPair : Pairing Bool Bool :=
  ⟨fun m => some (!m), fun w => some (!w), by decide⟩

-- Either side can receive all first choices in a stable pairing. The
-- proposer-optimality theorem pins down which of the two runs GS can return.
example : Pairing.Stable opposed identityPair ∧ Pairing.Stable opposed swappedPair ∧
    (gs opposed).IsPerfect ∧ ∀ m, (gs opposed).mPartner m = some m := by
  have stableId : Pairing.Stable opposed identityPair := by
    simp [Pairing.Stable, Pairing.BlockingPair, identityPair, PreferenceProfile.mPrefers, opposed]
  have stableSwap : Pairing.Stable opposed swappedPair := by
    intro m w
    cases m <;> cases w <;>
      simp [Pairing.BlockingPair, swappedPair, PreferenceProfile.wPrefers, opposed]
  have perfect := gs_perfect opposed rfl
  refine ⟨stableId, stableSwap, perfect, ?_⟩
  intro m
  obtain ⟨w, hw⟩ := perfect.1 m
  have valid : validPartner opposed m m := ⟨identityPair, stableId, rfl⟩
  have opt := gs_man_optimal opposed m w hw m valid
  rw [hw]
  by_cases he : m = w
  · rw [he]
  · simp [PreferenceProfile.mPrefers, opposed, he] at opt

end MatchingBoundaries
