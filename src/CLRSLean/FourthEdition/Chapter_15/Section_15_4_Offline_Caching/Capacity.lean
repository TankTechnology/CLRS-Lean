import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.Optimality.Trace
import CLRSLean.FourthEdition.Chapter_27.Section_27_3_Online_Caching.OfflineCompetitive

/-!
# 15.4. Farthest-in-future from an empty cache

`execute k xs` computes the final resident set and the number of misses.
Each miss fills a free slot if one is available. Only a full cache needs
the farthest-in-future rule. Sorting the resident pages fixes a deterministic
tie break, including when several pages will never be requested again.

The comparison class is the entire §27.3 `Schedule` relation. On a miss
such a schedule may discard several pages, even when it has room. Once our
cache is full, `completeTrace` extends the competing states to full caches by
keeping extra pages. A single application of the §15.4 exchange argument
then suffices for each recursive call on the remaining requests. During
compulsory fill, the same superset invariant works without any evictions.

The cost here is the number of cache misses. Sorting, looking ahead and
maintaining finite sets are outside this metric. All results about legal
schedules assume positive capacity.
-/

namespace CLRS.Caching.Belady

open Finset CLRS.OnlineCaching

/-- Stable eviction choice, minimizing the page number among tied residents. -/
def victim (C : Finset Page) (xs : List Page) : Page :=
  farthestInList (nextUse xs 0) (C.sort (· ≤ ·))

theorem victim_mem {C : Finset Page} (hC : C.Nonempty) (xs : List Page) :
    victim C xs ∈ C := by
  obtain ⟨p,hp⟩ := hC
  exact (mem_sort (· ≤ ·)).mp (mem_farthestInList
    (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).mpr hp)))

theorem victim_farthest {C : Finset Page} (xs : List Page) {q : Page} (hq : q ∈ C) :
    Farther (nextUse xs 0 (victim C xs)) (nextUse xs 0 q) :=
  farthestInList_spec (nextUse xs 0) (C.sort (· ≤ ·)) q ((mem_sort (· ≤ ·)).mpr hq)

/-- The lookahead list starts just after the current request. -/
def step (k : ℕ) (C : Finset Page) (p : Page) (xs : List Page) : Finset Page :=
  if p ∈ C then C
  else if C.card < k then insert p C
  else insert p (C.erase (victim C xs))

structure Result where
  resident : Finset Page
  misses : ℕ
  deriving DecidableEq

/-- Compute both projections in the same pass, charging exactly one per fault. -/
def run (k : ℕ) (C : Finset Page) : List Page → Result
  | [] => ⟨C, 0⟩
  | p :: xs =>
    let tail := run k (step k C p xs) xs
    ⟨tail.resident, (if p ∈ C then 0 else 1) + tail.misses⟩

def execute (k : ℕ) (xs : List Page) : Result := run k ∅ xs

variable {k : ℕ} {C B F : Finset Page} {xs : List Page} {p : Page} {cost : ℕ}

theorem step_fill (h : C.card < k) (p : Page) (xs : List Page) :
    step k C p xs = insert p C := by
  by_cases hp : p ∈ C <;> simp [step, hp, h]

theorem step_full (h : C.card = k) (p : Page) (xs : List Page) :
    step k C p xs = traceStepCache C (victim C xs) p := by
  simp only [step, h, lt_self_iff_false, if_false, traceStepCache]

theorem step_size (hk : 0 < k) (hC : C.card ≤ k) (p : Page) (xs : List Page) :
    (step k C p xs).card ≤ k := by
  unfold step
  split
  · exact hC
  next hp =>
    split
    · rw [card_insert_of_notMem hp]
      omega
    · have hne : C.Nonempty := card_pos.mp (by omega)
      rw [card_insert_of_notMem (by simp [hp]), card_erase_of_mem (victim_mem hne xs)]
      omega

/-- Each request obeys the Chapter 27 load, subset, hit and capacity laws. -/
theorem run_schedule (hk : 0 < k) (hC : C.card ≤ k) (xs : List Page) :
    Schedule k C xs (run k C xs).resident (run k C xs).misses := by
  induction xs generalizing C with
  | nil => exact .nil _ hC
  | cons p xs ih =>
    refine .cons C (step k C p xs) p xs _ _ hC ?_ ?_ ?_ (ih (step_size hk hC p xs))
    · unfold step
      split_ifs <;> simp_all
    · intro q hq
      unfold step at hq
      split_ifs at hq <;> simp_all; grind
    · intro hp
      simp [step, hp]

theorem execute_schedule (hk : 0 < k) (xs : List Page) :
    Schedule k ∅ xs (execute k xs).resident (execute k xs).misses :=
  run_schedule hk (by simp) xs

/-- If the requests fit, the only misses are the first loads of absent pages. -/
theorem run_of_fits (h : (C ∪ xs.toFinset).card ≤ k) :
    (run k C xs).resident = C ∪ xs.toFinset ∧
      (run k C xs).misses + C.card = (C ∪ xs.toFinset).card := by
  induction xs generalizing C with
  | nil => simp [run]
  | cons p xs ih =>
    have heq : C ∪ (p :: xs).toFinset = insert p C ∪ xs.toFinset := by
      ext q
      simp
    rw [heq] at h ⊢
    have hi := ih (C := insert p C) h
    by_cases hp : p ∈ C
    · rw [insert_eq_of_mem hp] at hi ⊢
      simpa [run, step, hp] using hi
    · have hcap := (card_le_card (subset_union_left (s₁ := insert p C) (s₂ := xs.toFinset))).trans h
      rw [card_insert_of_notMem hp] at hcap
      rw [run, step_fill (show C.card < k by omega)]
      simp only [hp, if_false]
      rw [card_insert_of_notMem hp] at hi
      exact ⟨hi.1, by omega⟩

theorem execute_of_fits (h : xs.toFinset.card ≤ k) :
    (execute k xs).resident = xs.toFinset ∧ (execute k xs).misses = xs.toFinset.card := by
  simpa [execute] using run_of_fits (C := ∅) (xs := xs) (k := k) (by simpa)


private def prepend (C : Finset Page) (p q : Page) (hq : q ∈ C)
    (T : LegalTrace (traceStepCache C q p) xs) : LegalTrace C (p :: xs) where
  cache := fun | 0 => C | t+1 => T.cache t
  evict := fun | 0 => q | t+1 => T.evict t
  init := rfl
  step t ht := by
    cases t with
    | zero => exact T.init
    | succ t => exact T.step t (by simpa using ht)
  evict_mem t ht := by
    cases t with
    | zero => exact fun _ => hq
    | succ t => exact T.evict_mem t (by simpa using ht)

private def tailTrace (T : LegalTrace C (p :: xs)) : LegalTrace (T.cache 1) xs where
  cache t := T.cache (t + 1)
  evict t := T.evict (t + 1)
  init := rfl
  step t ht := T.step (t + 1) (by simpa using ht)
  evict_mem t ht := T.evict_mem (t + 1) (by simpa using ht)

private theorem traceMisses_cons (T : LegalTrace C (p :: xs)) :
    traceMisses T = (if p ∈ C then 0 else 1) + traceMisses (tailTrace T) := by
  unfold traceMisses
  rw [List.length_cons, sum_range_shift]
  simp only [traceFaultAt, tailTrace, List.getD_cons_zero, List.getD_cons_succ, T.init]
  rfl

private theorem miss_le (hsub : B ⊆ C) (p : Page) :
    (if p ∈ C then 0 else 1 : ℕ) ≤ (if p ∈ B then 0 else 1) := by
  by_cases hp : p ∈ B
  · simp [hp, hsub hp]
  · rw [if_neg hp]
    split <;> simp

/-- A full cache can cover even a competing step that discards several pages.
On a miss, choose a page the competitor does not keep. -/
private theorem coverStep {D : Finset Page} (hk : 0 < k) (hc : C.card = k)
    (hd : D.card ≤ k) (hload : p ∈ D) (hsub : D ⊆ insert p C) :
    ∃ q ∈ C, D ⊆ traceStepCache C q p := by
  by_cases hp : p ∈ C
  · obtain ⟨q,hq⟩ := card_pos.mp (show 0 < C.card by omega)
    exact ⟨q,hq, by simpa [traceStepCache, hp] using hsub⟩
  obtain ⟨q,hq,hqD⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (insert p C).card by rw [card_insert_of_notMem hp]; omega)
  refine ⟨q, (mem_insert.mp hq).resolve_left (by rintro rfl; contradiction), ?_⟩
  intro r hr
  rw [traceStepCache, if_neg hp, mem_insert, mem_erase]
  exact (mem_insert.mp (hsub hr)).imp_right (fun h => ⟨by rintro rfl; contradiction, h⟩)

/-- Extend a competitor to a legal fixed-size trace without increasing misses. -/
private theorem completeTrace (hk : 0 < k) (h : Schedule k B xs F cost)
    (hc : C.card = k) (hsub : B ⊆ C) :
    ∃ T : LegalTrace C xs, traceMisses T ≤ cost := by
  induction h generalizing C with
  | nil => exact ⟨fifoTrace C [] (card_pos.mp (by omega)), by simp [traceMisses]⟩
  | cons B D p xs F cost size loads subset hit hs ih =>
    obtain ⟨q,hq,hcover⟩ := coverStep hk hc hs.start_size loads
      (subset.trans (insert_subset_insert p hsub))
    have hcard : (traceStepCache C q p).card = k := by
      by_cases hp : p ∈ C
      · simp [traceStepCache, hp, hc]
      rw [traceStepCache, if_neg hp, card_insert_of_notMem (by simp [hp]), card_erase_of_mem hq]
      omega
    obtain ⟨T,hT⟩ := ih hcard hcover
    refine ⟨prepend C p q hq T, ?_⟩
    rw [traceMisses_cons]
    exact Nat.add_le_add (miss_le hsub p) hT


/-- Exchange the first fault with a farthest-in-future eviction. The exchange
couples the two traces until both have the same resident pages again. -/
private theorem greedyFirst (T : LegalTrace C (p :: xs)) :
    ∃ U : LegalTrace C (p :: xs),
      U.cache 1 = traceStepCache C (victim C xs) p ∧ traceMisses U ≤ traceMisses T := by
  by_cases h : T.cache 1 = traceStepCache C (victim C xs) p
  · exact ⟨T,h,le_rfl⟩
  have hfirst : T.cache 1 = traceStepCache C (T.evict 0) p := by
    simpa only [T.init, List.getD_cons_zero, traceStepCache] using T.step 0 (by simp)
  have hp : p ∉ C := by
    intro hp
    exact h (by simp [hfirst, traceStepCache, hp])
  have hne : T.evict 0 ≠ victim C xs := fun he => h (by rw [hfirst, he])
  have hq : T.evict 0 ∈ C := by
    simpa [T.init] using T.evict_mem 0 (by simp) (by simpa [T.init])
  have hv := victim_mem (show C.Nonempty from ⟨_, hq⟩) xs
  have hd : OnePageDiff (traceStepCache C (victim C xs) p) (T.cache 1)
      (T.evict 0) (victim C xs) := by
    rw [hfirst]
    simp only [traceStepCache, if_neg hp]
    exact OnePageDiff.of_common_fault hp hv hq hne
  obtain ⟨U,_,hu,hle⟩ := exists_coupled_suffix T 1 (by decide) (by simp)
    (traceStepCache C (victim C xs) p) (victim C xs) (T.evict 0) (victim C xs)
    (by simpa [T.init] using fun _ => hv) (by simp [T.init]) hd (victim_farthest xs hq)
  exact ⟨U,hu,hle⟩

/-- Optimality after filling all slots. -/
theorem full_optimal (hk : 0 < k) (hC : C.card = k) (T : LegalTrace C xs) :
    (run k C xs).misses ≤ traceMisses T := by
  induction xs generalizing C with
  | nil => simp [run]
  | cons p xs ih =>
    obtain ⟨U,hfirst,hle⟩ := greedyFirst T
    have card : (U.cache 1).card = k :=
      (legalTrace_card U (card_pos.mp (by omega)) 1 (by simp)).trans hC
    apply le_trans _ hle
    rw [run, traceMisses_cons U, step_full hC, ← hfirst]
    exact Nat.add_le_add_left (ih card (tailTrace U)) _

/-- Greedy even beats a competitor that starts with a subset of its pages.
The invariant persists during fill. Once full, complete the competitor to a
fixed-size trace and apply the exchange theorem. -/
theorem run_optimal (hk : 0 < k) (h : Schedule k B xs F cost)
    (hc : C.card ≤ k) (hsub : B ⊆ C) : (run k C xs).misses ≤ cost := by
  induction h generalizing C with
  | nil => simp [run]
  | cons B D p xs F cost size loads subset hit hs ih =>
    rcases lt_or_eq_of_le hc with hfree | hfull
    · rw [run, step_fill hfree]
      exact Nat.add_le_add (miss_le hsub p)
        (ih ((card_insert_le p C).trans hfree) (subset.trans (insert_subset_insert p hsub)))
    · obtain ⟨T,hle⟩ := completeTrace hk (.cons B D p xs F cost size loads subset hit hs)
        hfull hsub
      exact (full_optimal hk hfull T).trans hle

theorem execute_optimal (hk : 0 < k) (h : Schedule k ∅ xs F cost) :
    (execute k xs).misses ≤ cost :=
  run_optimal hk h (by simp) (Subset.refl _)

/-- The computed cost is attained and minimal among all legal offline schedules. -/
theorem execute_isLeast (hk : 0 < k) (xs : List Page) :
    IsLeast {c | ∃ F, Schedule k ∅ xs F c} (execute k xs).misses :=
  ⟨⟨_, execute_schedule hk xs⟩, by
    rintro c ⟨F,h⟩
    exact execute_optimal hk h⟩

/-- Compare actual LRU misses with the computed offline optimum. -/
theorem lru_le_belady (hk : 0 < k) (xs : List Page) :
    lruMissesGo k [] xs ≤ k * (execute k xs).misses + k :=
  (execute_schedule hk xs).lru_k_competitive hk

end CLRS.Caching.Belady
