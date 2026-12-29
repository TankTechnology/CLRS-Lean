import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.Capacity
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas

/-!
# Offline caching with precomputed next uses

A backward pass labels each request with the number of requests remaining at
the next occurrence of that page. Zero denotes no later occurrence. The
smallest such label therefore has the farthest next use. While replaying the
labels, a priority queue ordered by label and then page number supports the
same deterministic eviction as the reference algorithm. The forward pass
never inspects future requests.

The backward counter charges one lookup and one update per request. The
priority counter charges a minimum lookup, deletion or insertion as one
operation each. It excludes the internals of balanced trees, resident set
operations and allocation of the diagnostic resident trace.
-/

namespace CLRS.Caching.Belady.IndexedEviction

/-- The priority of page p just before reading xs. -/
def rank (xs : List Page) (p : Page) : Nat :=
  match nextUse xs 0 p with
  | none => 0
  | some j => xs.length - j

private theorem rank_cons (p : Page) (xs : List Page) (q : Page) :
    rank (p :: xs) q = if p = q then xs.length + 1 else rank xs q := by
  simp only [rank, nextUse, List.drop_zero, List.findIdx?_cons, decide_eq_true_eq, List.length_cons]
  by_cases h : p = q
  · simp [h]
  · cases xs.findIdx? (fun r => decide (r = q)) <;> simp [h]

private theorem rank_le_iff (xs : List Page) (p q : Page) :
    rank xs p ≤ rank xs q ↔ Farther (nextUse xs 0 p) (nextUse xs 0 q) := by
  have bounds (r : Page) (j : Nat) (h : nextUse xs 0 r = some j) : j < xs.length := by
    simpa using (nextUse_eq_some_iff.mp h).choose
  unfold rank
  cases hp : nextUse xs 0 p <;> cases hq : nextUse xs 0 q <;> simp [Farther]
  all_goals first | have := bounds p _ hp; have := bounds q _ hq; omega
                  | have := bounds p _ hp; omega

structure Request where
  page : Page
  current : Nat
  nextRank : Nat
  deriving Repr, DecidableEq

structure Prepared where
  index : Std.TreeMap Page Nat
  ticks : Nat
  requests : List Request
  work : Nat

/-- Right-to-left traversal. Each emitted record contains both keys needed
to update the priority queue on a hit. -/
def prepare : List Page → Prepared
  | [] => ⟨∅, 0, [], 0⟩
  | p :: xs =>
    let a := prepare xs
    let stamp := a.ticks + 1
    ⟨a.index.insert p stamp, stamp, ⟨p, stamp, (a.index[p]?).getD 0⟩ :: a.requests, a.work + 2⟩

/-- The maintained index gives the next position in every suffix. -/
theorem prepare_correct (xs : List Page) :
    (prepare xs).ticks = xs.length ∧ (prepare xs).work = 2 * xs.length ∧
      ∀ p, ((prepare xs).index[p]?).getD 0 = rank xs p := by
  induction xs with
  | nil => simp [prepare, rank, nextUse]
  | cons p xs ih =>
    simp only [prepare, ih.1, ih.2.1, List.length_cons]
    refine ⟨trivial, by omega, ?_⟩
    intro q
    simp only [Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, rank_cons]
    split <;> simp [ih.2.2]

abbrev Key := Lex (Nat × Page)
abbrev Queue := Std.TreeSet Key

local instance : Std.LawfulEqCmp (compare (α := Key)) where
  compare_self := compare_eq_iff_eq.mpr rfl
  eq_of_compare := compare_eq_iff_eq.mp

def key (xs : List Page) (p : Page) : Key := toLex (rank xs p, p)

/-- The sorted reference scan chooses the lexicographic minimum, including
the lowest page among all tied farthest residents. -/
private theorem scan_le (xs ys : List Page) (sorted : ys.Pairwise (· ≤ ·)) :
    ∀ q ∈ ys, key xs (farthestInList (nextUse xs 0) ys) ≤ key xs q := by
  induction ys with
  | nil => simp
  | cons p ys ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp sorted
    intro q hq
    by_cases empty : ys = []
    · subst ys
      simp at hq
      subst q
      simp [farthestInList]
    let v := farthestInList (nextUse xs 0) ys
    rw [farthestInList, if_neg empty]
    dsimp only
    split
    next h =>
      have minKey : key xs p ≤ key xs v := by
        have hr : rank xs p ≤ rank xs v := (rank_le_iff xs p v).mpr h
        have hp : p ≤ v := before _ (mem_farthestInList empty)
        exact Prod.Lex.toLex_le_toLex.mpr (hr.lt_or_eq.imp_right (fun e => ⟨e,hp⟩))
      rcases List.mem_cons.mp hq with rfl | h
      · exact le_rfl
      · exact minKey.trans (ih tail q h)
    next h =>
      have hv : rank xs v < rank xs p := lt_of_not_ge (mt (rank_le_iff xs p v).mp h)
      rcases List.mem_cons.mp hq with rfl | h
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hv)
      · exact ih tail q h

/-- Exactly one priority entry for each resident, no entries for other pages. -/
def Valid (Q : Queue) (C : Finset Page) (xs : List Page) : Prop :=
  ∀ z, z ∈ Q ↔ ∃ q ∈ C, z = key xs q

theorem minimum_eq {Q : Queue} {C : Finset Page} {xs : List Page}
    (h : Valid Q C xs) (hne : C.Nonempty) :
    Q.min? = some (key xs (victim C xs)) := by
  apply Std.TreeSet.min?_eq_some_iff_mem_and_forall.mpr
  refine ⟨(h _).mpr ⟨_, victim_mem hne xs, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨q, hq, rfl⟩ := (h z).mp hz
  rw [Ordering.isLE_iff_ne_gt]
  apply compare_le_iff_le.mpr
  exact scan_le xs _ (C.pairwise_sort (· ≤ ·)) q ((Finset.mem_sort (· ≤ ·)).mpr hq)

private theorem Valid.erase {Q : Queue} {C : Finset Page} {xs : List Page}
    (h : Valid Q C xs) (p : Page) :
    Valid (Q.erase (key xs p)) (C.erase p) xs := by
  intro z
  rw [Std.TreeSet.mem_erase, Ne, compare_eq_iff_eq, h]
  constructor
  · rintro ⟨hne, q, hq, rfl⟩
    exact ⟨q, Finset.mem_erase.mpr ⟨fun e => hne (e ▸ rfl), hq⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
    exact ⟨fun e => hne (congrArg (fun k => (ofLex k).2) e.symm), q, hm, rfl⟩

private theorem Valid.insert {Q : Queue} {C : Finset Page} {xs : List Page}
    (h : Valid Q C xs) (p : Page) :
    Valid (Q.insert (key xs p)) (Insert.insert p C) xs := by
  intro z
  rw [Std.TreeSet.mem_insert, compare_eq_iff_eq, h]
  constructor
  · rintro (rfl | ⟨q,hq,rfl⟩)
    · exact ⟨p, by simp, rfl⟩
    · exact ⟨q, Finset.mem_insert_of_mem hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Or.inl rfl
    · exact Or.inr ⟨q,hq,rfl⟩

private theorem Valid.advance {Q : Queue} {C : Finset Page} {xs : List Page} {p : Page}
    (h : Valid Q C (p :: xs)) (miss : p ∉ C) : Valid Q C xs := by
  intro z
  rw [h]
  refine exists_congr fun q => and_congr_right fun hq => ?_
  have ne : p ≠ q := fun e => miss (e ▸ hq)
  simp [key, rank_cons, ne]

structure Transition where
  resident : Finset Page
  queue : Queue
  priorityOps : Nat

/-- A hit updates the existing priority. A compulsory fill inserts directly.
A full miss uses the minimum key, whose second component is the victim. -/
def update (k : Nat) (C : Finset Page) (Q : Queue) (r : Request) : Transition :=
  let newKey : Key := toLex (r.nextRank, r.page)
  if r.page ∈ C then
    ⟨C, (Q.erase (toLex (r.current, r.page))).insert newKey, 2⟩
  else if C.card < k then
    ⟨insert r.page C, Q.insert newKey, 1⟩
  else
    let z := Q.min?.getD (toLex (0,0))
    ⟨insert r.page (C.erase (ofLex z).2), (Q.erase z).insert newKey, 3⟩

/-- Each step advances the queue invariant to the suffix remaining after this request. -/
theorem update_correct {k : Nat} (hk : 0 < k) {C : Finset Page} {Q : Queue}
    {p : Page} {xs : List Page} (valid : Valid Q C (p :: xs)) :
    let r := update k C Q ⟨p, xs.length + 1, rank xs p⟩
    r.resident = Belady.step k C p xs ∧ Valid r.queue (Belady.step k C p xs) xs ∧
    r.priorityOps ≤ 3 := by
  have old : toLex (xs.length + 1, p) = key (p :: xs) p := by simp [key, rank_cons]
  dsimp only [update]
  by_cases hit : p ∈ C
  · simp only [hit, if_true, old, Belady.step]
    have hv := ((valid.erase p).advance (by simp)).insert p
    rw [Finset.insert_erase hit] at hv
    exact ⟨trivial, hv, by decide⟩
  · have live := valid.advance hit
    by_cases free : C.card < k
    · simp only [hit, if_false, free, if_true, Belady.step]
      exact ⟨trivial, live.insert p, by decide⟩
    · have hne : C.Nonempty := Finset.card_pos.mp (by omega)
      simp only [hit, if_false, free, Belady.step, minimum_eq live hne, Option.getD_some]
      exact ⟨rfl, (live.erase _).insert p, by decide⟩

/-- One priority operation fills a free slot, two replace the priority on a
hit, and three select and replace the minimum on a full miss, including ties. -/
theorem update_charge (k : Nat) (C : Finset Page) (Q : Queue) (r : Request) :
    (update k C Q r).priorityOps =
      if r.page ∈ C then 2 else if C.card < k then 1 else 3 := by
  unfold update
  split_ifs <;> rfl

structure Trace where
  result : Belady.Result
  states : List (Finset Page)
  priorityOps : Nat
  deriving DecidableEq

/-- Record the post-request resident set to check every boundary. -/
def replay (k : Nat) (C : Finset Page) (Q : Queue) : List Request → Trace
  | [] => ⟨⟨C, 0⟩, [], 0⟩
  | r :: rs =>
    let u := update k C Q r
    let t := replay k u.resident u.queue rs
    ⟨⟨t.result.resident, (if r.page ∈ C then 0 else 1) + t.result.misses⟩,
      u.resident :: t.states, u.priorityOps + t.priorityOps⟩

/-- The successive states of the suffix-scanning policy. -/
def reference (k : Nat) (C : Finset Page) : List Page → List (Finset Page)
  | [] => []
  | p :: xs =>
    let D := Belady.step k C p xs
    D :: reference k D xs

private theorem replay_correct {k : Nat} (hk : 0 < k) (xs : List Page) {Q : Queue}
    {C : Finset Page} (valid : Valid Q C xs) :
    let t := replay k C Q (prepare xs).requests
    t.result = Belady.run k C xs ∧ t.states = reference k C xs ∧
    t.priorityOps ≤ 3 * xs.length := by
  induction xs generalizing C Q with
  | nil => exact ⟨rfl, rfl, Nat.zero_le _⟩
  | cons p xs ih =>
    have prep := prepare_correct xs
    obtain ⟨hr, inv, cost⟩ := update_correct hk valid
    obtain ⟨result, trace, tail⟩ := ih inv
    simp only [prepare, prep.1, prep.2.2, replay, hr, result, trace, reference, Belady.run,
      List.length_cons, Nat.mul_add, Nat.mul_one]
    exact ⟨trivial, trivial, (Nat.add_le_add cost tail).trans_eq (Nat.add_comm _ _)⟩

structure Execution extends Trace where
  preprocessOps : Nat
  deriving DecidableEq

/-- Build the next-occurrence index once, then process the annotated stream. -/
def execute (k : Nat) (xs : List Page) : Execution :=
  let a := prepare xs
  ⟨replay k ∅ ∅ a.requests, a.work⟩

/-- The whole resident sequence, final state and misses agree with the
deterministic reference, with separate operation counts for the two passes. -/
theorem execute_correct {k : Nat} (hk : 0 < k) (xs : List Page) :
    let r := execute k xs
    r.result = Belady.execute k xs ∧ r.states = reference k ∅ xs ∧
    r.preprocessOps = 2 * xs.length ∧ r.priorityOps ≤ 3 * xs.length := by
  obtain ⟨result, trace, cost⟩ := replay_correct hk xs (Q := ∅) (C := ∅)
    (by intro z; simp)
  exact ⟨result, trace, (prepare_correct xs).2.1, cost⟩

/-- The indexed execution attains the minimum over all legal schedules. -/
theorem execute_optimal {k : Nat} (hk : 0 < k) (xs : List Page) :
    IsLeast {c | ∃ F, CLRS.OnlineCaching.Schedule k ∅ xs F c} (execute k xs).result.misses := by
  rw [(execute_correct hk xs).1]
  exact Belady.execute_isLeast hk xs

end CLRS.Caching.Belady.IndexedEviction
