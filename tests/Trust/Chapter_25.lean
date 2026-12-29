import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_25

/-! # Chapter 25 flagship trust surface -/

#check CLRS.Matchings.berge_maximum_iff_no_augmentingPath
#check CLRS.Matchings.flowMethod_finds_maximum_matching_with_bfs
#check CLRS.Matchings.flowMethod_finds_maximum_matching_with_attached_cost
#check CLRS.StableMarriage.gs_man_optimal
#check CLRS.AssignmentProblem.Problem.hungarian_constructs_optimal

#assert_axioms CLRS.Matchings.berge_maximum_iff_no_augmentingPath
#assert_axioms CLRS.Matchings.flowMethod_finds_maximum_matching_with_bfs
#assert_axioms CLRS.Matchings.flowMethod_finds_maximum_matching_with_attached_cost
#assert_axioms CLRS.StableMarriage.gs_man_optimal
#assert_axioms CLRS.AssignmentProblem.Problem.hungarian_constructs_optimal

example :
    let G : CLRS.Chapter26.BipartiteGraph Bool :=
      { L := {false}
        R := {true}
        h_disjoint := by decide
        h_cover := by decide
        E := {(false, true)}
        hE_subset := by decide }
    (CLRS.Chapter26.Matching.empty G).size = 0 := by
  rfl

#assert_axioms CLRS.AssignmentProblem.Problem.Hungarian.augment_tight
#assert_axioms CLRS.AssignmentProblem.Problem.Hungarian.Valid.grow
#assert_axioms CLRS.AssignmentProblem.Problem.Hungarian.Valid.pivot
#assert_axioms CLRS.AssignmentProblem.Problem.hungarian_optimal
#assert_axioms CLRS.AssignmentProblem.Problem.hungarian_certificate
#assert_axioms CLRS.AssignmentProblem.Problem.hungarian_work

example {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (P : CLRS.AssignmentProblem.Problem V) :
    let out := P.hungarian.state
    out.matching.Perfect ∧ P.Feasible out.potential ∧
      P.IsTightMatching out.potential out.matching ∧
      P.cost out.matching = P.G.L.sum out.potential + P.G.R.sum out.potential :=
  CLRS.AssignmentProblem.Problem.hungarian_certificate P

universe u v

-- §25.1 Maximum bipartite matching revisited
open CLRS.Matchings in
example {V : Type u} [Fintype V] [DecidableEq V]
    (G : CLRS.Chapter26.BipartiteGraph V) :
    let run := costedMatchingRun G
    run.matching.IsMaximum ∧
      run.flow.isMaximal ∧
        run.flow.IsIntegral ∧
          run.flow.value = ↑run.matching.size ∧
            run.work ≤
                2 * flowArcCount G +
                  G.L.card * matchingAttemptWorkBudget G ∧
              run.augmentations ≤ G.L.card :=
  CLRS.Matchings.flowMethod_finds_maximum_matching_with_attached_cost G

-- §25.2 The stable-marriage problem
#assert_axioms CLRS.StableMarriage.gs_stable
open CLRS.StableMarriage in
example {M : Type u} [Fintype M] [DecidableEq M] {W : Type v}
    [Fintype W] [DecidableEq W] (P : CLRS.Matchings.PreferenceProfile M W) :
    CLRS.Matchings.Pairing.Stable P (gs P) :=
  CLRS.StableMarriage.gs_stable P

open CLRS.StableMarriage in
example {M : Type u} [Fintype M] [DecidableEq M] {W : Type v}
    [Fintype W] [DecidableEq W] (P : CLRS.Matchings.PreferenceProfile M W)
    (m : M) (w : W) :
    (gs P).mPartner m = some w →
      ∀ (w' : W), validPartner P m w' → ¬P.mPrefers m w' w :=
  CLRS.StableMarriage.gs_man_optimal P m w

universe depthU1 depthU2

-- §25.3
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] [LinearOrder V]
      (P : CLRS.AssignmentProblem.Problem V),
      have w := P.hungarian.work;
      have n := P.G.L.card;
      w.augmentations = n ∧ w.shifts ≤ n ^ 2 ∧ w.slacks ≤ n ^ 3 ∧ w.scans ≤ n ^ 3 ∧ w.edits ≤ 2 * n ^ 2 :=
  CLRS.AssignmentProblem.Problem.hungarian_work

-- §25.1
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] {G : CLRS.Chapter26.BipartiteGraph V}
      (M : CLRS.Chapter26.Matching V G), M.IsMaximum ↔ ¬∃ p, CLRS.Matchings.IsAugmentingPath G M p :=
  CLRS.Matchings.berge_maximum_iff_no_augmentingPath

-- §25.2
#assert_axioms CLRS.StableMarriage.gs_woman_pessimal
example :
    ∀ {M : Type depthU1} [Fintype M] [DecidableEq M] {W : Type depthU2} [Fintype W]
      [DecidableEq W] (P : CLRS.Matchings.PreferenceProfile M W) (w : W) (m₀ : M),
      (CLRS.StableMarriage.gs P).wPartner w = Option.some m₀ →
        ∀ (μ : CLRS.Matchings.Pairing M W),
          CLRS.Matchings.Pairing.Stable P μ → ∀ (m' : M), μ.wPartner w = Option.some m' → ¬P.wPrefers w m₀ m' :=
  CLRS.StableMarriage.gs_woman_pessimal

-- §25.3
#assert_axioms CLRS.AssignmentProblem.Problem.augmentable_or_adjustable_tight
example :
    ∀ {V : Type depthU1} [Fintype V] [DecidableEq V] {P : CLRS.AssignmentProblem.Problem V}
      {y : V → ℝ} {M : CLRS.Chapter26.Matching V P.G} (tree : P.HungarianTree y M),
      P.Feasible y →
        P.IsTightMatching y M →
          (∃ M' y', P.Feasible y' ∧ P.IsTightMatching y' M' ∧ M'.size = M.size + 1) ∨
            ∃ y', P.Feasible y' ∧ P.IsTightMatching y' M ∧ ∃ tree' : P.HungarianTree y' M, tree.T.card < tree'.T.card :=
  CLRS.AssignmentProblem.Problem.augmentable_or_adjustable_tight

-- §25.2
#assert_axioms CLRS.StableMarriage.Queued.Lists.executeQueue_stable
example :
    ∀ {m n : ℕ} (L : CLRS.StableMarriage.Queued.Lists m n), CLRS.Matchings.Pairing.Stable L.profile L.result :=
  CLRS.StableMarriage.Queued.Lists.executeQueue_stable

-- §25.2
#assert_axioms CLRS.StableMarriage.Queued.Lists.executeQueue_optimal
example :
    ∀ {m n : ℕ} (L : CLRS.StableMarriage.Queued.Lists m n) (i : Fin m) (j : Fin n),
      CLRS.StableMarriage.validPartner L.profile i j →
        ∃ k, L.result.mPartner i = Option.some k ∧ L.profile.mRank i k ≤ L.profile.mRank i j :=
  CLRS.StableMarriage.Queued.Lists.executeQueue_optimal

-- §25.2
#assert_axioms CLRS.StableMarriage.Queued.Lists.executeQueue_work
example :
    ∀ {m n : ℕ} (L : CLRS.StableMarriage.Queued.Lists m n),
      have t := L.executeQueue;
      t.proposals ≤ m * n ∧
        t.pushes + t.proposals ≤ m + 2 * (m * n) ∧
          t.cursorReads + t.proposals ≤ 3 * (m * n) ∧ L.preprocessing = 2 * (m * n) :=
  CLRS.StableMarriage.Queued.Lists.executeQueue_work
