import CLRSLean.FourthEdition.Chapter_25.Section_25_2_Stable_Marriage.S3_Optimality

/-!
# 25.2. Deferred acceptance with a FIFO queue and indexed ranks

A proposer reads the next entry of a ranked list through a cursor. A receiver
uses a precomputed rank table and keeps the better of its current holder and
the newcomer. The loser rejoins the queue only if another proposal is possible.

Two inductive facts drive the proof. A receiver holds someone at least as good
as every previous proposer. A rejected pair cannot belong to *any* stable
pairing, since the winning proposer would form a blocking pair with that
receiver. The second fact also handles proposers who exhaust their lists.
-/

namespace CLRS.StableMarriage.Queued
open CLRS.Matchings Finset

variable {m n : ℕ}

/-- Each forward permutation lists receivers in preference order. Receiver
rows give the rank of each proposer, with rank zero preferred. -/
structure Lists (m n : ℕ) where
  order : Fin m → Equiv.Perm (Fin n)
  ranks : Fin n → Equiv.Perm (Fin m)

namespace Lists

variable (L : Lists m n)

def profile : PreferenceProfile (Fin m) (Fin n) where
  mRank i j := ((L.order i).symm j).val
  wRank j i := (L.ranks j i).val
  h_mRank_injective i := fun _ _ h => (L.order i).symm.injective (Fin.ext h)
  h_wRank_injective j := fun _ _ h => (L.ranks j).injective (Fin.ext h)

structure Tables (m n : ℕ) where
  next : Vector (Vector (Fin n) n) m
  rank : Vector (Vector ℕ m) n

/-- Two rectangular tables are populated once, including for unequal sides. -/
def prepare : Tables m n :=
  ⟨Vector.ofFn (fun i => Vector.ofFn (L.order i)),
   Vector.ofFn (fun j => Vector.ofFn (fun i => (L.ranks j i).val))⟩

def preprocessing : ℕ :=
  (L.prepare.next.size * n) + (L.prepare.rank.size * m)

theorem preprocessing_eq : L.preprocessing = 2 * (m*n) := by
  simp [preprocessing]
  ring

structure State (m n : ℕ) where
  tables : Tables m n
  held : Fin n → Option (Fin m)
  cursor : Fin m → ℕ
  queue : List (Fin m)
  proposals : ℕ
  pushes : ℕ
  cursorReads : ℕ

variable (s : State m n)

def Free (i : Fin m) : Prop := ∀ j, s.held j ≠ some i

def Pending (i : Fin m) : Prop := Free s i ∧ s.cursor i < n

/-- The queue stores exactly the free proposers with a remaining choice. -/
structure Valid : Prop where
  built : s.tables = L.prepare
  bound : ∀ i, s.cursor i ≤ n
  last : ∀ j i, s.held j = some i → s.cursor i = L.profile.mRank i j + 1
  best : ∀ i j, L.profile.mRank i j < s.cursor i →
    ∃ x, s.held j = some x ∧ L.profile.wRank j x ≤ L.profile.wRank j i
  safe : ∀ i j, validPartner L.profile i j → L.profile.mRank i j < s.cursor i →
    s.held j = some i
  ready : ∀ i, i ∈ s.queue ↔ Pending s i
  nodup : s.queue.Nodup
  count : s.proposals = ∑ i, s.cursor i
  queueCost : s.pushes ≤ m + s.proposals
  reads : s.proposals ≤ s.cursorReads ∧ s.cursorReads ≤ 2 * s.proposals

def initial : State m n :=
  let q := if n = 0 then [] else List.finRange m
  ⟨L.prepare, fun _ => none, fun _ => 0, q, 0, q.length, 0⟩

theorem valid_initial : L.Valid (L.initial) := by
  constructor
  · rfl
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · simp [initial]
  · intro i
    by_cases h : n = 0 <;> simp [initial, Pending, Free, h]; omega
  · by_cases h : n = 0 <;> simp [initial, h, List.nodup_finRange]
  · simp [initial]
  · by_cases h : n = 0 <;> simp [initial, h]
  · simp [initial]

/-- At most one loser is available for re-enqueueing. -/
def choose (i : Fin m) (j : Fin n) : Fin m × Option (Fin m) :=
  match s.held j with
  | none => (i, none)
  | some x =>
    let row := s.tables.rank.get j
    if row.get i < row.get x then (i, some x) else (x, some i)

private theorem choose_spec (hvalid : L.Valid s) (i : Fin m) (j : Fin n) :
    let win := (choose s i j).1
    let lose := (choose s i j).2
    (win = i ∨ s.held j = some win) ∧
    L.profile.wRank j win ≤ L.profile.wRank j i ∧
    (∀ x, s.held j = some x → L.profile.wRank j win ≤ L.profile.wRank j x) ∧
    (∀ x, lose = some x → x = i ∨ s.held j = some x) ∧
    (∀ x, x = i ∨ s.held j = some x → x ≠ win → lose = some x) := by
  cases h : s.held j with
  | none => simp [choose, h]
  | some x =>
    simp only [choose, h, hvalid.built, prepare, Vector.get_ofFn, profile]
    split <;> simp_all; omega

def enqueue {n : ℕ} (c : Fin m → ℕ) (lose : Option (Fin m)) : List (Fin m) :=
  lose.toList.filter fun i => c i < n

def propose (i : Fin m) (tail : List (Fin m)) (j : Fin n) : State m n :=
  let choice := choose s i j
  let c := Function.update s.cursor i (s.cursor i + 1)
  let more := enqueue (n := n) c choice.2
  ⟨s.tables, Function.update s.held j (some choice.1), c, tail ++ more,
   s.proposals + 1, s.pushes + more.length, s.cursorReads + 1 + choice.2.toList.length⟩

private theorem unique (h : L.Valid s) {i : Fin m} {j k : Fin n}
    (hj : s.held j = some i) (hk : s.held k = some i) : j = k :=
  L.profile.h_mRank_injective i
    (Nat.succ.inj ((h.last j i hj).symm.trans (h.last k i hk)))

/-- A winning proposer would block a stable pairing that assigned the
receiver to any strictly worse proposer. -/
private theorem safe_winner (h : L.Valid s) (i : Fin m) (j : Fin n)
    (hi : Free s i) (hj : s.cursor i = L.profile.mRank i j)
    (winner : Fin m) (hw : winner = i ∨ s.held j = some winner)
    (x : Fin m) (hx : validPartner L.profile x j)
    (hr : L.profile.wRank j winner ≤ L.profile.wRank j x) :
    winner = x := by
  by_contra hne
  obtain ⟨μ, hμ, hx⟩ := hx
  have hm := (μ.h_consistency x j).mp hx
  apply hμ winner j
  constructor
  · exact Or.inr ⟨x, hm, lt_of_le_of_ne hr
      (fun he => hne (L.profile.h_wRank_injective j he))⟩
  cases hk : μ.mPartner winner with
  | none => exact Or.inl rfl
  | some k =>
    refine Or.inr ⟨k, rfl, ?_⟩
    have hne' : k ≠ j := by
      rintro rfl
      exact hne (Option.some.inj (((μ.h_consistency _ _).mp hk).symm.trans hm))
    apply lt_of_not_ge
    intro hle
    have hlt := lt_of_le_of_ne hle (fun e => hne' (L.profile.h_mRank_injective _ e))
    have hprop : L.profile.mRank winner k < s.cursor winner := by
      rcases hw with rfl | hold
      · exact hlt.trans_eq hj.symm
      rw [h.last _ _ hold]
      omega
    have hold := h.safe _ _ ⟨μ,hμ,hk⟩ hprop
    rcases hw with rfl | hold'
    · exact hi _ hold
    exact hne' (L.unique s h hold hold')

private theorem free_after (i : Fin m) (j : Fin n) (hi : Free s i)
    (x : Fin m) :
    let win := (choose s i j).1
    (choose s i j).2 = some x → x ≠ win := by
  cases he : s.held j with
  | none => simp [choose, he]
  | some y =>
    have hn : i ≠ y := fun e => hi j (by rw [e]; exact he)
    simp only [choose, he]
    split <;> simp <;> grind

private theorem valid_propose (h : L.Valid s) (i : Fin m) (tail : List (Fin m))
    (hq : s.queue = i :: tail) (j : Fin n) (hj : s.cursor i = L.profile.mRank i j) :
    L.Valid (propose s i tail j) := by
  obtain ⟨hi, hc⟩ := (h.ready i).mp (by simp [hq])
  let win := (choose s i j).1
  let lose := (choose s i j).2
  let c := Function.update s.cursor i (s.cursor i + 1)
  let t := propose s i tail j
  have hcself : c i = s.cursor i + 1 := Function.update_self ..
  have hcother {x} (hx : x ≠ i) : c x = s.cursor x := Function.update_of_ne hx ..
  have hwin : t.held j = some win := Function.update_self ..
  have hother {k} (hk : k ≠ j) : t.held k = s.held k := Function.update_of_ne hk ..
  obtain ⟨hw, hwle, hwold, hl, hl'⟩ := L.choose_spec s h i j
  have hnew (x k) (hk : L.profile.mRank x k < c x) :
      L.profile.mRank x k < s.cursor x ∨ x = i ∧ k = j := by
    by_cases he : x = i
    · subst x
      rw [hcself] at hk
      exact (Nat.lt_succ_iff.mp hk).lt_or_eq.imp_right
        (fun e => ⟨rfl, L.profile.h_mRank_injective i (e.trans hj)⟩)
    exact Or.inl (by rwa [hcother he] at hk)
  have hn := h.nodup
  rw [hq, List.nodup_cons] at hn
  have ht (x) (hx : x ∈ tail) : Free s x ∧ s.cursor x < n ∧ x ≠ i := by
    obtain ⟨hf, hb⟩ := (h.ready x).mp (by simp [hq,hx])
    exact ⟨hf,hb,fun he => hn.1 (he ▸ hx)⟩
  have hxwin (x) (hx : x ∈ tail) : x ≠ win := by
    obtain ⟨hf, _,hne⟩ := ht _ hx
    intro he
    rcases hw with e | e
    · exact hne (he.trans e)
    exact hf j (by rw [he]; exact e)
  have hm (x) : x ∈ enqueue (n := n) c lose ↔ lose = some x ∧ c x < n := by
    simp [enqueue]
  have hlx (x) (hx : x ∈ enqueue (n := n) c lose) : x = i ∨ s.held j = some x :=
    hl x ((hm x).mp hx).1
  change L.Valid t
  constructor
  · exact h.built
  · intro x
    change c x ≤ n
    by_cases he : x = i
    · rw [he, hcself]; omega
    rw [hcother he]
    exact h.bound _
  · intro k x hx
    change c x = _
    by_cases hk : k = j
    · subst k
      rw [hwin] at hx
      have e : win = x := Option.some.inj hx
      subst x
      rcases hw with he | he
      · change win = i at he
        rw [he, hcself, hj]
      have ne : win ≠ i := fun e => hi j (by rw [← e]; exact he)
      rw [hcother ne]
      exact h.last _ _ he
    rw [hother hk] at hx
    rw [hcother (show x ≠ i from fun e => hi k (by rw [← e]; exact hx))]
    exact h.last _ _ hx
  · intro x k hx
    rcases hnew x k hx with old | ⟨rfl,rfl⟩
    · obtain ⟨u,hu,hr⟩ := h.best x k old
      by_cases hk : k = j
      · subst k
        exact ⟨win,hwin,(hwold u hu).trans hr⟩
      exact ⟨u,(hother hk).trans hu,hr⟩
    exact ⟨win,hwin,hwle⟩
  · intro x k hv hx
    have hz : x = i ∧ k = j ∨ s.held k = some x :=
      (hnew x k hx).symm.imp_right (h.safe x k hv)
    by_cases hk : k = j
    · subst k
      have le : L.profile.wRank j win ≤ L.profile.wRank j x := by
        rcases hz with ⟨rfl,_⟩ | hold
        · exact hwle
        exact hwold _ hold
      rw [hwin, L.safe_winner s h i j hi hj win hw x hv le]
    exact (hother hk).trans (hz.resolve_left fun h => hk h.2)
  · intro x
    change x ∈ tail ++ enqueue (n := n) c lose ↔ Free t x ∧ c x < n
    rw [List.mem_append]
    constructor
    · rintro (hx | hx)
      · obtain ⟨hf,hb,hne⟩ := ht _ hx
        refine ⟨?_, by rwa [hcother hne]⟩
        intro k
        by_cases hk : k = j
        · rw [hk, hwin]; exact fun e => hxwin x hx (Option.some.inj e).symm
        rw [hother hk]
        exact hf k
      · obtain ⟨he,hb⟩ := (hm x).mp hx
        refine ⟨?_,hb⟩
        intro k
        by_cases hk : k = j
        · rw [hk, hwin]
          exact fun e => free_after s i j hi x he (Option.some.inj e).symm
        rw [hother hk]
        rcases hlx _ hx with rfl | hold
        · exact hi k
        exact fun e => hk (L.unique s h e hold)
    rintro ⟨hf,hb⟩
    by_cases he : x = i ∨ s.held j = some x
    · right
      exact (hm x).mpr ⟨hl' x he (fun e => hf j (by rw [e]; exact hwin)),hb⟩
    push Not at he
    have hf' : Free s x := by
      intro k
      by_cases hk : k = j
      · exact hk ▸ he.2
      rw [← hother hk]
      exact hf k
    have hx := (h.ready x).mpr ⟨hf', by rwa [hcother he.1] at hb⟩
    rw [hq] at hx
    exact Or.inl ((List.mem_cons.mp hx).resolve_left he.1)
  · change (tail ++ enqueue (n := n) c lose).Nodup
    refine List.nodup_append.mpr ⟨hn.2, ?_, ?_⟩
    · exact List.Nodup.filter _ (by cases lose <;> simp)
    intro x hx y hy he
    subst y
    obtain ⟨hf,_,hne⟩ := ht _ hx
    exact (hlx _ hy).elim hne (hf j)
  · change s.proposals + 1 = ∑ x, Function.update s.cursor i (s.cursor i + 1) x
    rw [h.count, Finset.sum_update_of_mem (mem_univ _),
      ← Finset.add_sum_erase _ s.cursor (mem_univ i)]
    rw [Finset.sdiff_singleton_eq_erase]
    omega
  · change s.pushes + (enqueue (n := n) c lose).length ≤ m + (s.proposals + 1)
    have hp := h.queueCost
    have hb : (enqueue (n := n) c lose).length ≤ 1 := by
      apply le_trans (List.length_filter_le _ _)
      cases lose <;> simp
    omega
  · change s.proposals + 1 ≤ s.cursorReads + 1 + lose.toList.length ∧
      s.cursorReads + 1 + lose.toList.length ≤ 2 * (s.proposals + 1)
    have hr := h.reads
    cases lose <;> simp only [Option.toList, List.length_cons, List.length_nil] <;> omega

/-- One FIFO pop, one cursor read and one proposal. Exhausted proposers
never re-enter the queue. -/
def step : State m n :=
  match s.queue with
  | [] => s
  | i :: tail =>
    if hc : s.cursor i < n then
      propose s i tail ((s.tables.next.get i).get ⟨s.cursor i, hc⟩)
    else s

theorem step_valid (h : L.Valid s) :
    L.Valid (step s) ∧
      (s.queue ≠ [] → (step s).proposals = s.proposals + 1) := by
  rw [step]
  cases hq : s.queue with
  | nil => exact ⟨h, by simp⟩
  | cons i tail =>
    have hc := ((h.ready i).mp (by simp [hq])).2
    dsimp only
    rw [dif_pos hc]
    exact ⟨L.valid_propose s h i tail hq _ (by simp [profile, h.built, prepare]), fun _ => rfl⟩

theorem proposal_bound (h : L.Valid s) : s.proposals ≤ m*n := by
  rw [h.count]
  simpa using (Finset.sum_le_sum (s := univ) (fun i _ => h.bound i))

private theorem pending_lt (h : L.Valid s) (hq : s.queue ≠ []) : s.proposals < m*n := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hq
  rw [h.count]
  have hlt := Finset.sum_lt_sum (s := univ) (f := s.cursor) (g := fun _ => n)
    (fun x _ => h.bound x) ⟨i, mem_univ _, ((h.ready i).mp hi).2⟩
  simpa using hlt

/-- Stop as soon as the queue is empty. The product bound supplies fuel. -/
def run : ℕ → State m n → State m n
  | 0, t => t
  | fuel+1, t => if t.queue.isEmpty then t else run fuel (step t)

private theorem run_valid (fuel : ℕ) (h : L.Valid s) (henough : m*n ≤ s.proposals + fuel) :
    L.Valid (run fuel s) ∧ (run fuel s).queue = [] := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨h, by_contra fun hn => ?_⟩
    have hlt := L.pending_lt s h hn
    omega
  | succ fuel ih =>
    by_cases hq : s.queue = []
    · simp [run, hq, h]
    have ht := L.step_valid s h
    rw [run, if_neg (by simp [hq])]
    exact ih _ ht.1 (by rw [ht.2 hq]; omega)

def executeQueue := run (m*n) (L.initial)

theorem executeQueue_valid : L.Valid L.executeQueue ∧ L.executeQueue.queue = [] :=
  L.run_valid _ _ L.valid_initial (by simp [initial])

/-- Find an output partner by reading the receiver at the last cursor
position, then verifying that the receiver still holds this proposer. -/
def partner (i : Fin m) : Option (Fin n) :=
  if hc : s.cursor i - 1 < n then
    let j := (s.tables.next.get i).get ⟨s.cursor i - 1, hc⟩
    if s.held j = some i then some j else none
  else none

theorem partner_iff (h : L.Valid s) (i : Fin m) (j : Fin n) :
    partner s i = some j ↔ s.held j = some i := by
  constructor
  · unfold partner
    split
    · dsimp only
      split
      · rename_i he
        intro eq
        rw [← Option.some.inj eq]
        exact he
      · simp
    · simp
  intro he
  have hc : s.cursor i - 1 < n := by
    rw [h.last _ _ he]
    simp [profile]
  have hh : (⟨s.cursor i - 1,hc⟩ : Fin n) = (L.order i).symm j := by
    ext
    simp [h.last _ _ he, profile]
  rw [partner, dif_pos hc]
  simp [h.built, prepare, hh, he]

/-- Both partner maps are derived from the final receiver table. -/
def result : Pairing (Fin m) (Fin n) :=
  ⟨partner L.executeQueue, L.executeQueue.held,
    L.partner_iff _ L.executeQueue_valid.1⟩

private theorem desired (i : Fin m) (j : Fin n)
    (hd : L.result.mPartner i = none ∨
      ∃ k, L.result.mPartner i = some k ∧ L.profile.mPrefers i j k) :
    L.profile.mRank i j < L.executeQueue.cursor i := by
  obtain ⟨h,hq⟩ := L.executeQueue_valid
  rcases hd with hf | ⟨k,hk,hp⟩
  · have hfree : Free L.executeQueue i := by
      intro k he
      have hh := (L.result.h_consistency i k).mpr he
      rw [hf] at hh
      contradiction
    have hfull : n ≤ L.executeQueue.cursor i := by
      by_contra! hlt
      have hi := (h.ready i).mpr ⟨hfree,hlt⟩
      simp [hq] at hi
    exact ((L.order i).symm j).isLt.trans_le hfull
  rw [h.last k i ((L.result.h_consistency i k).mp hk)]
  exact Nat.lt_succ_of_lt hp

theorem executeQueue_stable : Pairing.Stable L.profile L.result := by
  intro i j block
  obtain ⟨x,hx,hbest⟩ :=
    L.executeQueue_valid.1.best _ _ (L.desired i j block.2)
  change L.result.wPartner j = some x at hx
  rcases block.1 with hh | ⟨y,hy,hp⟩
  · rw [hx] at hh
    contradiction
  have he := Option.some.inj (hy.symm.trans hx)
  subst y
  exact hbest.not_gt hp

/-- Every valid partner is weakly worse than the returned one. In particular,
any proposer left unmatched has no partner in any stable pairing. -/
theorem executeQueue_optimal (i : Fin m) (j : Fin n) (hv : validPartner L.profile i j) :
    ∃ k, L.result.mPartner i = some k ∧ L.profile.mRank i k ≤ L.profile.mRank i j := by
  have h := L.executeQueue_valid.1
  cases he : L.result.mPartner i with
  | none =>
    have hx := h.safe _ _ hv (L.desired i j (Or.inl he))
    have hm := (L.result.h_consistency i j).mpr hx
    rw [he] at hm
    contradiction
  | some k =>
    refine ⟨k,rfl,le_of_not_gt fun hp => ?_⟩
    have hx := h.safe _ _ hv (L.desired i j (Or.inr ⟨k,he,hp⟩))
    have hm := (L.result.h_consistency i j).mpr hx
    have heq := Option.some.inj (he.symm.trans hm)
    subst k
    exact lt_irrefl _ hp

/-- Every queue entry is popped at most once per proposal. Each proposal
advances one cursor, reads its old value and may read the loser's cursor. -/
theorem executeQueue_work :
    let t := L.executeQueue
    t.proposals ≤ m*n ∧ t.pushes + t.proposals ≤ m + 2*(m*n) ∧
    t.cursorReads + t.proposals ≤ 3*(m*n) ∧ L.preprocessing = 2*(m*n) := by
  have h := L.executeQueue_valid.1
  have hb := L.proposal_bound _ h
  have hr := h.reads
  have hq := h.queueCost
  exact ⟨hb,by omega,by omega,L.preprocessing_eq⟩

end Lists
end CLRS.StableMarriage.Queued
