import CLRSLean.Experiments.Flow.HungarianOperations

/-!
# Signed Hungarian execution

An alternating tree grows by one new column on every nonfinal pivot.
The successful pivot increases the matching cardinality by one, preserving
dual feasibility and tightness. Each pivot reports the number of slack
entries it inspected. Separate counters track cell construction, filtering,
refresh, the target sets of label shifts, partner probes and path edits.
-/

namespace CLRS.Experiments.Assignment

open Chapter26 AssignmentProblem AssignmentProblem.Problem Finset

variable {V : Type} [Fintype V] [LinearOrder V]
variable {P : Input V} {y : V → ℤ}

structure Event (V : Type) where
  row : V
  col : V
  delta : ℤ
  scan : ℕ
  augmented : Bool
  deriving Repr

def scans (es : List (Event V)) := (es.map Event.scan).sum

structure Phase (P : Input V) (M : Matching V P.G) (fuel : ℕ) where
  state : State P
  events : List (Event V)
  size_eq : state.M.size = M.size + 1
  steps : events.length ≤ fuel
  work : scans events ≤ fuel * P.G.R.card
  charges : Charges
  charged : charges.total ≤ phaseBudget P.G.R.card fuel

/-- Grow one alternating tree with the same partner list until a free column is found. -/
def searchWith (M : Matching V P.G) (ps : Partners (P := P) M) :
    (fuel : ℕ) → (y : V → ℤ) → (t : Tree P y M) → (es : Table V) → Valid t es →
    P.model.Feasible (labels y) → P.model.IsTightMatching (labels y) M →
    P.G.R.card - t.T.card ≤ fuel → Phase P M fuel
  | 0, _, t, _, _, _, _, h => by
    have hp := card_pos.mpr (tree_R_diff_T_nonempty t)
    rw [card_sdiff_of_subset t.hT_subset] at hp
    change 0 < P.G.R.card - t.T.card at hp
    omega
  | k+1, y, t, es, valid, hy, ht, h => by
    let e := choose es (nonempty valid)
    let y' := shift y e.gap t.S t.T
    let next := changeTree t e.gap
    have z := pivot valid hy
    have feasible : P.model.Feasible (labels y') := z.1
    have hl : e.parent ∈ t.S := z.2.1
    have hr : e.col ∈ P.G.R := z.2.2.1
    have hout : e.col ∉ t.T := z.2.2.2.1
    have hedge : P.model.Tight (labels y') e.parent e.col := z.2.2.2.2
    have tight' : P.model.IsTightMatching (labels y') M := tight t e.gap ht
    have hs : es.length ≤ P.G.R.card := by simpa [Input.model] using valid.length_le
    let q := probe Prod.snd e.col ps.edges
    have spec := probe_spec Prod.snd e.col ps.edges
    have hp : q.2 ≤ P.G.R.card := spec.1.trans ps.bound
    have htgt := label_bound t
    match hq : q.1 with
    | some pair =>
      let u := pair.1
      have hu : (u,e.col) ∈ M.edges := by
        have he := spec.2.1 _ hq
        rw [← he.2]
        exact (ps.mem _).mp he.1
      let grown := growWith next e.parent e.col hl hr hout hedge u hu
      let upd := update P y' e.gap u e.col es
      have ok : Valid grown upd := update_with_partner valid e.gap _ _ hl hr hout hedge u hu
      have hnext : P.G.R.card - grown.T.card ≤ k := by
        change P.G.R.card - (insert e.col t.T).card ≤ k
        rw [card_insert_of_notMem hout]
        omega
      let tail := searchWith M ps k y' grown upd ok feasible tight' hnext
      exact ⟨tail.state, ⟨e.parent,e.col,e.gap,es.length,false⟩ :: tail.events, tail.size_eq,
        Nat.succ_le_succ tail.steps, by
          rw [Nat.succ_mul,Nat.add_comm]
          simp only [scans,List.map_cons,List.sum_cons]
          exact Nat.add_le_add hs tail.work,
        (Charges.mk 0 es.length upd.length (t.S.card + t.T.card) q.2 0 0).add tail.charges, by
          have hu' : upd.length ≤ es.length := by
            simp only [upd,update,List.length_map]
            exact List.length_filter_le _ _
          have hh := tail.charged
          rw [Charges.total_add]
          unfold phaseBudget at hh ⊢
          rw [Nat.succ_mul]
          simp only [Charges.total] at hh ⊢
          omega⟩
    | none =>
      have hm : e.col ∉ M.matchedRight := by
        intro hmem
        obtain ⟨u,hu⟩ := (M.mem_matchedRight_iff _).mp hmem
        exact (spec.2.2 hq).2 _ ((ps.mem _).mpr hu) rfl
      have free : M.IsUnmatchedRight e.col :=
        (M.isUnmatchedRight_iff_not_matched _).mpr (mt (M.mem_matchedRight_iff _).mpr hm)
      let out := augmentMeasured ps next e.parent e.col hl hr hout hedge free tight'
      exact ⟨⟨out.result,y',feasible,out.tight⟩,[⟨e.parent,e.col,e.gap,es.length,true⟩],out.size_eq,
        Nat.succ_pos _, by simp [scans]; exact hs.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
        { labels := t.S.card + t.T.card, probes := q.2, reverseProbes := out.probes,
          edits := out.edits }, by
          have := out.probes_le
          have := out.edits_le
          simp only [Charges.total,phaseBudget,Nat.succ_mul]
          omega⟩

/-- Enumerate the matching only once for the entire phase. -/
def search (M : Matching V P.G) := searchWith (P := P) M (partners (P := P) M)

structure Result (P : Input V) (phases : ℕ) where
  state : State P
  events : List (Event V)
  perfect : state.M.Perfect
  steps : events.length ≤ phases * P.G.R.card
  work : scans events ≤ phases * (P.G.R.card * P.G.R.card)
  charges : Charges
  charged : charges.total ≤ phases * (P.G.R.card + phaseBudget P.G.R.card P.G.R.card)

def solve : (k : ℕ) → (s : State P) → s.M.size + k = P.G.L.card → Result P k
  | 0, s, h => ⟨s,[],h,Nat.zero_le _,Nat.zero_le _,{},Nat.zero_le _⟩
  | k+1, s, h => by
    have hlt : s.M.size < P.G.L.card := by omega
    let rem := P.G.L \ s.M.matchedLeft
    have hne : rem.Nonempty := Hungarian.root_nonempty (P := P.model) s.M hlt
    let u := rem.min' hne
    have hu := mem_sdiff.mp (min'_mem rem hne)
    have free : s.M.IsUnmatchedLeft u :=
      (s.M.isUnmatchedLeft_iff_not_matched _).mpr (mt (s.M.mem_matchedLeft_iff _).mpr hu.2)
    let entries := seed P s.y u
    let a := search (P := P) s.M P.G.R.card s.y (first u hu.1 free) entries
      (seed_valid u hu.1 free) s.feasible s.tight (Nat.sub_le _ _)
    let tail := solve k a.state (by rw [a.size_eq]; omega)
    exact ⟨tail.state,a.events ++ tail.events,tail.perfect,
      by rw [List.length_append,Nat.succ_mul,Nat.add_comm]; exact Nat.add_le_add tail.steps a.steps,
      by rw [Nat.succ_mul,Nat.add_comm]
         simp only [scans,List.map_append,List.sum_append]
         exact Nat.add_le_add a.work tail.work,
      ({ seeded := entries.length : Charges }.add a.charges).add tail.charges, by
        rw [Charges.total_add,Charges.total_add,Nat.succ_mul,Nat.add_comm]
        refine Nat.add_le_add tail.charged (Nat.add_le_add ?_ a.charged)
        simp [Charges.total,entries,seed]⟩

/-- Start with row minima, zero column labels and an empty matching. -/
def hungarian (P : Input V) : Result P P.G.L.card :=
  solve _ (start P) (by simp [start])

theorem hungarian_checked (P : Input V) :
    check P (hungarian P).state.M.edges (hungarian P).state.y = true :=
  check_state P _ (hungarian P).perfect

theorem hungarian_correct (P : Input V) :
    let s := (hungarian P).state
    P.model.Optimal s.M ∧ P.model.Feasible (labels s.y) ∧
      primal P s.M.edges = dual P s.y ∧ check P s.M.edges s.y = true := by
  let s := (hungarian P).state
  exact ⟨perfect_tight_optimal P.model s.feasible s.M (hungarian P).perfect s.tight,s.feasible,
    (check_sound P (hungarian_checked P)).2.2,hungarian_checked P⟩

theorem hungarian_work (P : Input V) :
    scans (hungarian P).events ≤ P.G.L.card ^ 3 ∧
      (hungarian P).events.length ≤ P.G.L.card ^ 2 := by
  refine ⟨(hungarian P).work.trans ?_,(hungarian P).steps.trans ?_⟩ <;>
    rw [← P.balanced] <;> exact le_of_eq (by ring)

/-- The execution bound includes slack scans, initialization of each slack table,
filter and refresh visits, label targets, forward and reverse partner probes,
and edge insertions and erasures. It excludes representation costs. -/
theorem hungarian_operation_bound (P : Input V) :
    let r := hungarian P
    let n := P.G.L.card
    scans r.events + r.charges.total ≤ 7 * n ^ 3 + 3 * n ^ 2 := by
  refine (Nat.add_le_add (hungarian_work P).1 (hungarian P).charged).trans ?_
  rw [← P.balanced]
  unfold phaseBudget
  exact le_of_eq (by ring)

end CLRS.Experiments.Assignment
