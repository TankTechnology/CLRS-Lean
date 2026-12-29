import CLRSLean.FourthEdition.Chapter_25.Section_25_3_Hungarian_Algorithm
import CLRSLean.FourthEdition.Chapter_25.Section_25_1_Maximum_Bipartite_Matching.FlowExecution.MatchingAugment

/-!
# 25.3. Hungarian tree with stored column slacks

The table lists exactly the right vertices outside the tree. Each entry
records the best left parent seen so far and its slack. A potential shift
subtracts the same amount from all surviving entries. Growing the tree
requires one new slack per surviving column, from the newly added left
vertex. Scans keep their first minimum and updates keep their old parent
on a tie.
-/

noncomputable section
namespace CLRS.AssignmentProblem.Problem.Hungarian

open Chapter26 Matchings

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Problem V} {y : V → ℝ}
  {M : Matching V P.G}

-- Reduce the proof eliminations used by the concrete swap implementation.
private theorem and_rec_apply {a b : Prop} {motive : a ∧ b → Sort*}
    (f : ∀ ha hb, motive ⟨ha,hb⟩) (h : a ∧ b) :
    @And.rec a b motive f h = f h.1 h.2 := by
  cases h
  rfl

/-- Every edge in an actual augmentation comes from the previous matching
or from the forward edges traversed by the update. -/
theorem augment_tight (ht : P.IsTightMatching y M) {p : List V}
    (hp : IsAugmentingPath P.G M p)
    (hf : ∀ e ∈ (altEdges p).1, P.Tight y e.1 e.2) :
    P.IsTightMatching y (augmentMatchingAlong M p hp).matching := by
  induction M, p, hp using augmentMatchingAlong.induct with
  | case1 M l r hp _ _ _ =>
    rw [augmentMatchingAlong]
    intro e he
    change e ∈ insert (l,r) M.edges at he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (hf (l,r) List.mem_cons_self).2.2
    · exact ht e he
  | case2 M l r l' rest hp step _ ih _ _ =>
    rw [augmentMatchingAlong]
    apply ih
    · intro e he
      simp only [step, augmentingSwapStep, and_rec_apply, swapAugmentingEdge] at he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact (hf (l,r) List.mem_cons_self).2.2
      · exact ht e (Finset.mem_of_mem_erase he)
    · exact fun e he => hf e (List.mem_cons_of_mem _ he)

theorem forward_tight (tree : HungarianTree P y M) {l r : V}
    (hl : l ∈ tree.S) (ht : P.Tight y l r) :
    ∀ e ∈ (altEdges (augmentingPath tree hl (r := r))).1, P.Tight y e.1 e.2 := by
  have hpath := pathToLeft_props P tree l hl
  intro e he
  unfold augmentingPath at he
  rw [(altEdges_append_single _ hpath.2.2.2.1 hpath.1).1] at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨hr,hpar,_⟩ := hpath.2.2.2.2.2.2.2.2.1 e he
    rw [← hpar]
    exact tree.htree_tight e.2 hr
  · rw [List.mem_singleton.mp he, hpath.2.2.1 hpath.1]
    exact ht

structure Entry (V : Type*) where
  col : V
  parent : V
  value : ℝ

abbrev Table (V : Type*) := List (Entry V)

/-- The table has exactly one attaining minimum per active column. -/
structure Valid (tree : HungarianTree P y M) (es : Table V) : Prop where
  nodup : (es.map Entry.col).Nodup
  covers : ∀ v, v ∈ es.map Entry.col ↔ v ∈ P.G.R ∧ v ∉ tree.T
  best : ∀ e ∈ es, e.parent ∈ tree.S ∧ e.value = P.slack y e.parent e.col ∧
    ∀ u ∈ tree.S, e.value ≤ P.slack y u e.col

variable {tree : HungarianTree P y M} {es : Table V}

theorem Valid.nonempty (h : Valid tree es) : es ≠ [] := by
  obtain ⟨r,hr⟩ := tree_R_diff_T_nonempty tree
  have := (h.covers r).mpr (Finset.mem_sdiff.mp hr)
  rintro rfl
  simp at this

theorem Valid.length_le (h : Valid tree es) : es.length ≤ P.G.R.card := by
  have hsub : (es.map Entry.col).toFinset ⊆ P.G.R := by
    intro v hv
    exact ((h.covers v).mp (List.mem_toFinset.mp hv)).1
  simpa [List.toFinset_card_of_nodup h.nodup] using Finset.card_le_card hsub

/-- Each call to the supplied function computes one fresh slack. -/
def evaluate {α : Type*} (f : α → Entry V) : List α → Table V × ℕ
  | [] => ([],0)
  | x :: xs =>
    let tail := evaluate f xs
    (f x :: tail.1, tail.2 + 1)

omit [Fintype V] [DecidableEq V] in
theorem evaluate_eq {α : Type*} (f : α → Entry V) (xs : List α) :
    evaluate f xs = (xs.map f, xs.length) := by
  induction xs <;> simp [evaluate, *]

/-- Select the first least slack, charging one inspection per remaining entry. -/
def scan (best : Entry V) : Table V → Entry V × ℕ
  | [] => (best,0)
  | e :: rest =>
    let tail := scan (if e.value < best.value then e else best) rest
    (tail.1, tail.2 + 1)

omit [Fintype V] [DecidableEq V] in
theorem scan_spec (best : Entry V) (es : Table V) :
    (scan best es).1 ∈ best :: es ∧
    (∀ e ∈ best :: es, (scan best es).1.value ≤ e.value) ∧
    (scan best es).2 = es.length := by
  induction es generalizing best with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan]
    split_ifs with hx
    · obtain ⟨hm,hl,hc⟩ := ih x
      refine ⟨List.mem_cons_of_mem _ hm, ?_, by simp [hc]⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact (hl x List.mem_cons_self).trans hx.le
      · exact hl e he
    · obtain ⟨hm,hl,hc⟩ := ih best
      refine ⟨?_, ?_, by simp [hc]⟩
      · simp only [List.mem_cons] at hm ⊢
        exact hm.imp_right Or.inr
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hl _ List.mem_cons_self
        rcases List.mem_cons.mp he with rfl | he
        · exact (hl _ List.mem_cons_self).trans (le_of_not_gt hx)
        · exact hl e (List.mem_cons_of_mem _ he)

def select : (es : Table V) → es ≠ [] → Entry V × ℕ
  | e :: rest, _ =>
    let r := scan e rest
    (r.1, r.2 + 1)

omit [Fintype V] [DecidableEq V] in
theorem select_spec (es : Table V) (hne : es ≠ []) :
    (select es hne).1 ∈ es ∧
    (∀ e ∈ es, (select es hne).1.value ≤ e.value) ∧
    (select es hne).2 = es.length := by
  match es with
  | e :: rest =>
    obtain ⟨hm,hl,hc⟩ := scan_spec e rest
    exact ⟨hm,hl,by simp [select, hc]⟩


def refresh (P : Problem V) (y' : V → ℝ) (δ : ℝ) (u : V) (e : Entry V) : Entry V :=
  let new := P.slack y' u e.col
  let old := e.value - δ
  if new < old then ⟨e.col,u,new⟩ else ⟨e.col,e.parent,old⟩

@[simp] theorem refresh_col (y' : V → ℝ) (δ : ℝ) (u : V) (e : Entry V) :
    (refresh P y' δ u e).col = e.col := by
  unfold refresh
  dsimp only
  split <;> rfl

def update (P : Problem V) (y' : V → ℝ) (δ : ℝ) (u r : V) (es : Table V) :=
  evaluate (refresh P y' δ u) (es.filter fun e => decide (e.col ≠ r))

theorem update_count (y' : V → ℝ) (δ : ℝ) (u r : V) (es : Table V) :
    (update P y' δ u r es).2 ≤ es.length := by
  rw [update, evaluate_eq]
  exact List.length_filter_le _ _

theorem update_cols (y' : V → ℝ) (δ : ℝ) (u r : V) (es : Table V) :
    (update P y' δ u r es).1.map Entry.col =
      (es.map Entry.col).filter fun c => decide (c ≠ r) := by
  simp [update, evaluate_eq, List.filter_map, Function.comp_def]

theorem Valid.grow (h : Valid tree es) (δ : ℝ) {l r : V} (hl : l ∈ tree.S)
    (hr : r ∈ P.G.R) (hout : r ∉ tree.T)
    (ht : P.Tight (P.adjustPotential y δ tree.S tree.T) l r)
    (hm : r ∈ M.matchedRight) :
    Valid (growTree (adjustTree tree δ) l r hl hr hout ht hm)
      (update P (P.adjustPotential y δ tree.S tree.T) δ (matchedPartner M hm) r es).1 := by
  let y' := P.adjustPotential y δ tree.S tree.T
  let u := matchedPartner M hm
  constructor
  · rw [update_cols]
    exact h.nodup.filter _
  · intro v
    rw [update_cols]
    change _ ↔ v ∈ P.G.R ∧ v ∉ insert r tree.T
    simp [h.covers, and_left_comm, and_comm]
  · intro z hz
    rw [update, evaluate_eq] at hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    obtain ⟨he, _⟩ := List.mem_filter.mp he
    obtain ⟨hpar, hval, hmin⟩ := h.best e he
    obtain ⟨heR, heT⟩ := (h.covers e.col).mp (List.mem_map_of_mem he)
    have heS : e.col ∉ tree.S := P.not_mem_S_of_mem_R tree.hS_subset heR
    have shift (a : V) (ha : a ∈ tree.S) :
        P.slack y' a e.col = P.slack y a e.col - δ := by
      simp [slack, y', adjustPotential, ha, heS, heT]
      ring
    have old (a : V) (ha : a ∈ tree.S) : e.value - δ ≤ P.slack y' a e.col := by
      rw [shift a ha]
      exact sub_le_sub (hmin a ha) le_rfl
    change (refresh P y' δ u e).parent ∈ insert u tree.S ∧
      (refresh P y' δ u e).value = P.slack y' (refresh P y' δ u e).parent
        (refresh P y' δ u e).col ∧
      ∀ a ∈ insert u tree.S, (refresh P y' δ u e).value ≤ P.slack y' a
        (refresh P y' δ u e).col
    unfold refresh
    dsimp only
    split
    case isTrue hlt =>
      refine ⟨Finset.mem_insert_self _ _, rfl, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · exact hlt.le.trans (old a ha)
    case isFalse hle =>
      refine ⟨Finset.mem_insert_of_mem hpar, (congrArg (· - δ) hval).trans
        (shift e.parent hpar).symm, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact le_of_not_gt hle
      · exact old a ha

/-- Use the selected entry's own parent and column to obtain the new tight
edge. This proof never selects an alternative attaining pair. -/
theorem Valid.pivot (h : Valid tree es) (hy : P.Feasible y) :
    let e := (select es h.nonempty).1
    let y' := P.adjustPotential y e.value tree.S tree.T
    P.Feasible y' ∧ e.parent ∈ tree.S ∧ e.col ∈ P.G.R ∧ e.col ∉ tree.T ∧
      P.Tight y' e.parent e.col := by
  let e := (select es h.nonempty).1
  obtain ⟨he, hmin, _⟩ := select_spec es h.nonempty
  obtain ⟨hl, hw, _⟩ := h.best e he
  obtain ⟨hr, hout⟩ := (h.covers e.col).mp (List.mem_map_of_mem he)
  have hδ : 0 ≤ e.value := by
    rw [hw, slack]
    exact sub_nonneg.mpr (hy _ (tree.hS_subset hl) _ hr)
  refine ⟨P.adjust_preserves_feasible hy hδ tree.hS_subset tree.hT_subset ?_,
    hl, hr, hout, tree.hS_subset hl, hr, ?_⟩
  · intro a ha b hb hb'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((h.covers b).mpr ⟨hb,hb'⟩)
    exact (hmin z hz).trans ((h.best z hz).2.2 a ha)
  · change P.adjustPotential y e.value tree.S tree.T e.parent +
      P.adjustPotential y e.value tree.S tree.T e.col = P.w e.parent e.col
    simp [adjustPotential, hl, P.not_mem_S_of_mem_R tree.hS_subset hr, hout, hw, slack]
    ring

end CLRS.AssignmentProblem.Problem.Hungarian
