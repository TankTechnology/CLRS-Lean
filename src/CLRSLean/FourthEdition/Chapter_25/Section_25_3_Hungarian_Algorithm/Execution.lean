import CLRSLean.FourthEdition.Chapter_25.Section_25_3_Hungarian_Algorithm.Slack

/-!
# 25.3. Hungarian assignment with a primal and dual certificate

The least unmatched left vertex starts each alternating tree. The initial
table follows increasing right-vertex order. A minimum-slack pivot shifts
potentials, then either grows the tree or augments the matching along the
actual path to the free column. The outer recursion removes exactly one
unmatched left vertex per phase.

The counters record fresh slack evaluations, entries inspected to select a
pivot, potential shifts (including zero shifts), and matching edits. They
exclude initial labels, ordering, filtering, partner searches, evaluation of
potential functions and path recovery. The cubic bounds below concern these
specific counts. The model uses classical exact real comparisons.
-/

noncomputable section
namespace CLRS.AssignmentProblem.Problem

open Chapter26 Matchings

namespace Hungarian

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Problem V}

/-- Counters produced by the scans and the concrete matching updates. -/
structure Work where
  slacks : ℕ
  scans : ℕ
  shifts : ℕ
  edits : ℕ
  augmentations : ℕ

def Work.add (a b : Work) : Work :=
  ⟨a.slacks + b.slacks, a.scans + b.scans, a.shifts + b.shifts, a.edits + b.edits,
    a.augmentations + b.augmentations⟩

/-- A primal matching and dual labels that agree on every matched edge. -/
structure State (P : Problem V) where
  matching : Matching V P.G
  potential : V → ℝ
  feasible : P.Feasible potential
  tight : P.IsTightMatching potential matching

/-- A tree search starts with its first table already constructed. It
refreshes at most one entry per surviving column in each nonfinal step. -/
structure Phase (P : Problem V) (M : Matching V P.G) (fuel : ℕ) where
  state : State P
  work : Work
  size_eq : state.matching.size = M.size + 1
  slacks_le : work.slacks ≤ (fuel - 1) * P.G.R.card
  scans_le : work.scans ≤ fuel * P.G.R.card
  shifts_le : work.shifts ≤ fuel
  edits_le : work.edits ≤ Fintype.card V
  augmentations_eq : work.augmentations = 1

/-- Each pivot consumes a new column. When it is already matched, the
matched row supplies one new candidate per remaining column. -/
def search (M : Matching V P.G) :
    (fuel : ℕ) → (y : V → ℝ) → (tree : HungarianTree P y M) →
    (es : Table V) → Valid tree es → P.Feasible y → P.IsTightMatching y M →
    P.G.R.card - tree.T.card ≤ fuel → Phase P M fuel
  | 0, _, tree, _, _, _, _, h => by
    have hpos := Finset.card_pos.mpr (tree_R_diff_T_nonempty tree)
    rw [Finset.card_sdiff_of_subset tree.hT_subset] at hpos
    omega
  | k + 1, y, tree, es, valid, hy, ht, hf => by
    let pick := select es valid.nonempty
    let e := pick.1
    let y' := P.adjustPotential y e.value tree.S tree.T
    let tree' := adjustTree tree e.value
    have pivot := valid.pivot hy
    have feasible : P.Feasible y' := pivot.1
    have hl : e.parent ∈ tree.S := pivot.2.1
    have hr : e.col ∈ P.G.R := pivot.2.2.1
    have hout : e.col ∉ tree.T := pivot.2.2.2.1
    have hedge : P.Tight y' e.parent e.col := pivot.2.2.2.2
    have tight : P.IsTightMatching y' M :=
      P.adjust_preserves_tight_of_matching ht tree.hS_subset tree.hT_subset (tree_lockstep tree)
    have hscan : pick.2 ≤ P.G.R.card :=
      (select_spec es valid.nonempty).2.2.le.trans valid.length_le
    if hm : e.col ∈ M.matchedRight then
      let next := growTree tree' e.parent e.col hl hr hout hedge hm
      let upd := update P y' e.value (matchedPartner M hm) e.col es
      have valid' : Valid next upd.1 := valid.grow e.value hl hr hout hedge hm
      have hnext : P.G.R.card - next.T.card ≤ k := by
        change P.G.R.card - (insert e.col tree.T).card ≤ k
        rw [Finset.card_insert_of_notMem hout]
        omega
      have hk : 1 ≤ k := by
        have hpos := Finset.card_pos.mpr (tree_R_diff_T_nonempty next)
        rw [Finset.card_sdiff_of_subset next.hT_subset] at hpos
        omega
      let tail := search M k y' next upd.1 valid' feasible tight hnext
      exact {
        state := tail.state
        work := ⟨upd.2 + tail.work.slacks, pick.2 + tail.work.scans, tail.work.shifts + 1,
          tail.work.edits, tail.work.augmentations⟩
        size_eq := tail.size_eq
        slacks_le := by
          have hu : upd.2 ≤ P.G.R.card :=
            (update_count y' e.value (matchedPartner M hm) e.col es).trans valid.length_le
          refine (Nat.add_le_add hu tail.slacks_le).trans ?_
          rw [Nat.add_sub_cancel, Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
        scans_le := by
          rw [Nat.succ_mul, Nat.add_comm (k * _)]
          exact Nat.add_le_add hscan tail.scans_le
        shifts_le := Nat.succ_le_succ tail.shifts_le
        edits_le := tail.edits_le
        augmentations_eq := tail.augmentations_eq }
    else
      have free : M.IsUnmatchedRight e.col :=
        (M.isUnmatchedRight_iff_not_matched _).mpr (mt (M.mem_matchedRight_iff _).mpr hm)
      let p := augmentingPath tree' hl (r := e.col)
      have hp : IsAugmentingPath P.G M p :=
        augmentingPath_isAugmenting tree' hl hr hout free hedge
      let a := augmentMatchingAlong M p hp
      exact {
        state := ⟨a.matching, y', feasible, augment_tight tight hp (forward_tight tree' hl hedge)⟩
        work := ⟨0,pick.2,1,a.work,1⟩
        size_eq := a.size_eq
        slacks_le := Nat.zero_le _
        scans_le := hscan.trans (Nat.le_mul_of_pos_left _ (by omega))
        shifts_le := Nat.succ_pos _
        edits_le := augmentMatchingAlong_work_le_vertexCard M p hp
        augmentations_eq := rfl }


section Ordered

variable [LinearOrder V]

/-- Starting with a singleton left tree makes the root the minimum in
every column, including tied columns. -/
def seed (P : Problem V) (y : V → ℝ) (u : V) :=
  evaluate (fun r => ⟨r,u,P.slack y u r⟩) (P.G.R.sort (· ≤ ·))

theorem seed_valid (y : V → ℝ) (M : Matching V P.G) (u : V)
    (hu : u ∈ P.G.L) (free : M.IsUnmatchedLeft u) :
    Valid (initialTree (P := P) (y := y) u hu free) (seed P y u).1 := by
  rw [seed, evaluate_eq]
  constructor
  · simp [List.map_map, Function.comp_def]
  · intro v
    simp [List.map_map, Function.comp_def, initialTree]
  · intro e he
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp he
    simp [initialTree]

theorem seed_count (P : Problem V) (y : V → ℝ) (u : V) :
    (seed P y u).2 = P.G.R.card := by
  simp [seed, evaluate_eq]

omit [LinearOrder V] in
theorem root_nonempty (M : Matching V P.G) (h : M.size < P.G.L.card) :
    (P.G.L \ M.matchedLeft).Nonempty := by
  obtain ⟨u,hu,hfree⟩ := P.free_left_vertex_of_not_perfect M h.ne
  exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, mt (M.mem_matchedLeft_iff _).mp
    ((M.isUnmatchedLeft_iff_not_matched _).mp hfree)⟩⟩

/-- The phase count also indexes the proof that every augmentation is used. -/
structure Result (P : Problem V) (phases : ℕ) where
  state : State P
  work : Work
  perfect : state.matching.Perfect
  slacks_le : work.slacks ≤ phases * (P.G.R.card * P.G.R.card)
  scans_le : work.scans ≤ phases * (P.G.R.card * P.G.R.card)
  shifts_le : work.shifts ≤ phases * P.G.R.card
  edits_le : work.edits ≤ phases * Fintype.card V
  augmentations_eq : work.augmentations = phases

/-- Run one fresh search for every unmatched row. -/
def solve : (k : ℕ) → (state : State P) → state.matching.size + k = P.G.L.card →
    Result P k
  | 0, st, h => by
    exact ⟨st, ⟨0,0,0,0,0⟩, h, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩
  | k + 1, st, h => by
    have hlt : st.matching.size < P.G.L.card := by omega
    let remaining := P.G.L \ st.matching.matchedLeft
    have hne : remaining.Nonempty := root_nonempty st.matching hlt
    let u := remaining.min' hne
    have hroot := Finset.mem_sdiff.mp (Finset.min'_mem remaining hne)
    have hu : u ∈ P.G.L := hroot.1
    have free : st.matching.IsUnmatchedLeft u :=
      (st.matching.isUnmatchedLeft_iff_not_matched _).mpr
        (mt (st.matching.mem_matchedLeft_iff _).mpr hroot.2)
    let init := seed P st.potential u
    let tree := initialTree (P := P) (y := st.potential) u hu free
    let a := search st.matching P.G.R.card st.potential tree init.1
      (seed_valid st.potential st.matching u hu free) st.feasible st.tight (by simp [tree,initialTree])
    have hnext : a.state.matching.size + k = P.G.L.card := by rw [a.size_eq]; omega
    let tail := solve k a.state hnext
    let first := { a.work with slacks := init.2 + a.work.slacks }
    have ha : first.slacks ≤ P.G.R.card * P.G.R.card := by
      have hpos : 1 ≤ P.G.R.card := by rw [← P.h_eq_card]; omega
      change init.2 + a.work.slacks ≤ _
      rw [show init.2 = P.G.R.card from seed_count _ _ _, Nat.add_comm]
      refine (Nat.add_le_add_right a.slacks_le _).trans ?_
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact {
      state := tail.state
      work := tail.work.add first
      perfect := tail.perfect
      slacks_le := by rw [Nat.succ_mul]; exact Nat.add_le_add tail.slacks_le ha
      scans_le := by rw [Nat.succ_mul]; exact Nat.add_le_add tail.scans_le a.scans_le
      shifts_le := by rw [Nat.succ_mul]; exact Nat.add_le_add tail.shifts_le a.shifts_le
      edits_le := by rw [Nat.succ_mul]; exact Nat.add_le_add tail.edits_le a.edits_le
      augmentations_eq := by
        simp only [Work.add, first, tail.augmentations_eq, a.augmentations_eq] }

end Ordered
end Hungarian

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (P : Problem V)

/-- The deterministic Hungarian execution. Its matching, potentials and
operation counters are projections of the very same recursion. -/
def hungarian : Hungarian.Result P P.G.L.card :=
  let init : Hungarian.State P :=
    ⟨Matching.empty P.G, P.initialPotential, P.initialPotential_feasible,
      by simp [IsTightMatching, Matching.empty]⟩
  Hungarian.solve P.G.L.card init (by simp [init])

theorem hungarian_optimal : P.Optimal P.hungarian.state.matching :=
  perfect_tight_optimal P P.hungarian.state.feasible _ P.hungarian.perfect P.hungarian.state.tight

/-- The returned certificate has zero duality gap and can be checked using
only the matching, the labels and the input weight table. -/
theorem hungarian_certificate :
    let out := P.hungarian.state
    out.matching.Perfect ∧ P.Feasible out.potential ∧
      P.IsTightMatching out.potential out.matching ∧
      P.cost out.matching = P.G.L.sum out.potential + P.G.R.sum out.potential := by
  let out := P.hungarian.state
  refine ⟨P.hungarian.perfect, out.feasible, out.tight, ?_⟩
  rw [← perfect_potential_sum_eq P out.matching P.hungarian.perfect out.potential]
  exact Finset.sum_congr rfl fun e he => (out.tight e he).symm

theorem hungarian_work :
    let w := P.hungarian.work
    let n := P.G.L.card
    w.augmentations = n ∧ w.shifts ≤ n ^ 2 ∧ w.slacks ≤ n ^ 3 ∧
      w.scans ≤ n ^ 3 ∧ w.edits ≤ 2 * n ^ 2 := by
  have hcard : Fintype.card V = P.G.L.card + P.G.R.card := by
    have h := Finset.card_union_add_card_inter P.G.L P.G.R
    simpa [P.G.h_cover, P.G.h_disjoint] using h
  refine ⟨P.hungarian.augmentations_eq, P.hungarian.shifts_le.trans ?_,
    P.hungarian.slacks_le.trans ?_, P.hungarian.scans_le.trans ?_, P.hungarian.edits_le.trans ?_⟩
  · rw [← P.h_eq_card, pow_two]
  · rw [← P.h_eq_card]
    exact le_of_eq (by ring)
  · rw [← P.h_eq_card]
    exact le_of_eq (by ring)
  · rw [hcard, ← P.h_eq_card]
    exact le_of_eq (by ring)

end CLRS.AssignmentProblem.Problem
