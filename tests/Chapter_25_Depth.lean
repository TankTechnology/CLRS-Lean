import CLRSLean.FourthEdition.Chapter_25
import CLRSLean.FourthEdition.Chapter_25.Section_25_1_Maximum_Bipartite_Matching.FlowExecution.CostedRun

open CLRS.Chapter26 CLRS.Matchings CLRS.StableMarriage

private def forks : BipartiteGraph (Fin 4) where
  L := {0,1}
  R := {2,3}
  h_disjoint := by decide
  h_cover := by decide
  E := {(0,2),(1,2),(1,3)}
  hE_subset := by decide

private def center : Matching (Fin 4) forks := ⟨{(1,2)}, by decide, by decide, by decide⟩
private def outer : Matching (Fin 4) forks := ⟨{(0,2),(1,3)}, by decide, by decide, by decide⟩

example : ¬ center.IsMaximum ∧ ¬ ∃ p, IsAugmentingPath forks outer p := by
  have hpath : IsAugmentingPath forks center [0,2,1,3] := by
    constructor
    · decide
    · exact ⟨2,rfl⟩
    · decide
    · decide +revert
    · decide +revert
    · decide +revert
    · decide +revert
    · decide
    · decide
  constructor
  · exact fun h => (CLRS.Matchings.berge_maximum_iff_no_augmentingPath center).mp h ⟨_,hpath⟩
  · apply (CLRS.Matchings.berge_maximum_iff_no_augmentingPath outer).mp
    intro m
    exact (CLRS.Matchings.Matching.size_le_left_card m).trans (by decide)

private def opposed : PreferenceProfile Bool Bool where
  mRank m w := if m = w then 0 else 1
  wRank w m := if m = w then 1 else 0
  h_mRank_injective := by unfold Function.Injective; decide
  h_wRank_injective := by unfold Function.Injective; decide

private def swapped : Pairing Bool Bool :=
  ⟨fun m => some (!m), fun w => some (!w), by decide⟩

example (w : Bool) : (gs opposed).wPartner w = some w ∧
    ¬ opposed.wPrefers w w (!w) ∧ opposed.wPrefers w (!w) w := by
  let same : Pairing Bool Bool := ⟨some,some,by decide⟩
  have hs : Pairing.Stable opposed same := by
    simp [Pairing.Stable, Pairing.BlockingPair, same, PreferenceProfile.mPrefers, opposed]
  have ht : Pairing.Stable opposed swapped := by
    intro i j
    cases i <;> cases j <;> simp [Pairing.BlockingPair, swapped, PreferenceProfile.wPrefers, opposed]
  obtain ⟨v,hv⟩ := (gs_perfect opposed rfl).1 w
  have opt := gs_man_optimal opposed w v hv w ⟨same,hs,rfl⟩
  have hw : w = v := by
    by_contra hn
    simp [PreferenceProfile.mPrefers, opposed, hn] at opt
  subst v
  have hm := ((gs opposed).h_consistency w w).mp hv
  exact ⟨hm, CLRS.StableMarriage.gs_woman_pessimal opposed w w hm swapped ht (!w) rfl,
    by cases w <;> simp [PreferenceProfile.wPrefers,opposed]⟩

open CLRS.AssignmentProblem CLRS.AssignmentProblem.Problem

-- Both rows initially prefer the same right vertex, or all edges tie.
private noncomputable def costs (tie : Bool) : Problem (Fin 4) where
  G := { forks with E := {(0,2),(0,3),(1,2),(1,3)}, hE_subset := by decide }
  w i j := if tie ∨ j = 2 then 0 else if i = 0 then 1 else 10
  h_complete := by decide
  h_eq_card := by decide

example (tie : Bool) :
    let w := (costs tie).hungarian.work
    w.augmentations = 2 ∧ w.shifts ≤ 4 ∧ w.slacks ≤ 8 ∧ w.scans ≤ 8 ∧ w.edits ≤ 8 := by
  have h := CLRS.AssignmentProblem.Problem.hungarian_work (costs tie)
  exact h

-- Vertex 3 must be matched in any perfect solution, yet each row has
-- strictly positive slack there at initialization. The returned tight
-- matching therefore witnesses a genuine increase in some label.
example :
    let P := costs false
    (∀ M : Matching _ P.G, M.Perfect → ¬ P.IsTightMatching P.initialPotential M) ∧
      ∃ v, P.initialPotential v < P.hungarian.state.potential v := by
  intro P
  have increase (M : Matching _ P.G) (hp : M.Perfect) (y : Fin 4 → ℝ)
      (ht : P.IsTightMatching y M) : ∃ v, P.initialPotential v < y v := by
    have hr : (3 : Fin 4) ∈ M.matchedRight := by
      rw [perfect_matchedRight_eq P M hp]
      decide
    obtain ⟨i,hi⟩ := (M.mem_matchedRight_iff 3).mp hr
    have hl : i ∈ P.G.L := M.mem_L_of_isMatchedLeft ⟨3,hi⟩
    have h2 := P.initialPotential_feasible i hl 2 (by decide)
    have h3 : P.initialPotential 3 = 0 := by
      rw [initialPotential, dif_neg (by decide)]
    have hz : P.initialPotential 2 = 0 := by
      rw [initialPotential, dif_neg (by decide)]
    have h0 : P.w i 2 = 0 := by simp [P,costs]
    have hpos : 0 < P.w i 3 := by
      simp [P,costs]
      split <;> norm_num
    have hsum : y i + y 3 = P.w i 3 := ht (i,3) hi
    by_contra! h
    linarith [h i,h 3]
  constructor
  · intro M hp ht
    obtain ⟨v,h⟩ := increase M hp _ ht
    exact lt_irrefl _ h
  exact increase _ P.hungarian.perfect _ P.hungarian.state.tight

private def singletonCost : Problem Bool where
  G := ⟨{false},{true}, by decide,by decide, {(false,true)},by decide⟩
  w _ _ := 3
  h_complete := by decide
  h_eq_card := by decide

example : ∃ M y, singletonCost.Feasible y ∧ singletonCost.IsTightMatching y M ∧ M.size = 1 := by
  let M := Matching.empty singletonCost.G
  let tree : singletonCost.HungarianTree 0 M :=
    initialTree false (by decide) (by simp [M, Matching.IsUnmatchedLeft, Matching.empty])
  have h := CLRS.AssignmentProblem.Problem.augmentable_or_adjustable_tight tree
    (by norm_num [Feasible, singletonCost]) (by simp [IsTightMatching, M, Matching.empty])
  rcases h with h | ⟨_,_,_,t,ht⟩
  · exact h
  · obtain ⟨r,hr⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt ht)
    have hbad := t.hT_matched r hr
    simp [M, Matching.empty, Matching.matchedRight] at hbad
