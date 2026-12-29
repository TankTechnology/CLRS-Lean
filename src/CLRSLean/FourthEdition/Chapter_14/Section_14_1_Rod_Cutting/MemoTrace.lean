import CLRSLean.FourthEdition.Chapter_14.Section_14_1_Rod_Cutting

/-!
# Accounting for top-down rod cutting

Each invocation records one cache hit or one newly computed length. The
first-cut loop charges a candidate before moving to the next cut. Counting
distinct cache additions works even from a partially populated cache and
requires no assumptions about the prices or the values already present.
-/

namespace CLRS.Chapter15.MemoTrace

abbrev Cache := Nat → Option Nat
abbrev Cut (n : Nat) := {c : Nat // 1 ≤ c ∧ c ≤ n}

structure Result where
  revenue : Nat
  cache : Cache
  hits : Nat
  computed : List Nat
  trials : Nat

def Result.erase (r : Result) := (r.revenue, r.cache)

def start (cache : Cache) : Result := ⟨0, cache, 0, [], 0⟩

def advance (p : Nat) (r sub : Result) : Result :=
  ⟨max r.revenue (p + sub.revenue), sub.cache, r.hits + sub.hits,
    r.computed ++ sub.computed, r.trials + sub.trials + 1⟩

def scan (price : Nat → Nat) {n : Nat} (recur : Cut n → Cache → Result)
    (cuts : List (Cut n)) (init : Result) : Result :=
  cuts.foldl (fun r c => advance (price c.val) r (recur c r.cache)) init

def finish (n : Nat) (r : Result) : Result :=
  ⟨r.revenue, Function.update r.cache n (some r.revenue), r.hits, r.computed ++ [n], r.trials⟩

def execute (price : Nat → Nat) (n : Nat) (cache : Cache) : Result :=
  match cache n with
  | some v => ⟨v, cache, 1, [], 0⟩
  | none =>
    finish n (scan price (fun c => execute price (n - c.val))
      (rodCutCandidatesBounded n) (start cache))
termination_by n
decreasing_by omega

/-- A log lists exactly the keys added by this execution, each once. -/
structure Delta (old new : Cache) (keys : List Nat) (bound : Nat) : Prop where
  preserve : ∀ k v, old k = some v → new k = some v
  fresh : ∀ k, k ∈ keys ↔ old k = none ∧ new k ≠ none
  nodup : keys.Nodup
  bounded : ∀ k ∈ keys, k < bound

private theorem Delta.refl (c : Cache) (n : Nat) : Delta c c [] n :=
  ⟨fun _ _ h => h, by simp, by simp, by simp⟩

variable {a b c : Cache} {xs ys : List Nat} {m n : Nat}

private theorem Delta.keep (d : Delta a b xs n) (k : Nat) (h : a k ≠ none) : b k ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
  exact Option.ne_none_iff_exists'.mpr ⟨v, d.preserve k v hv⟩

private theorem Delta.weaken (d : Delta a b xs m) (h : m ≤ n) : Delta a b xs n :=
  ⟨d.preserve, d.fresh, d.nodup, fun k hk => lt_of_lt_of_le (d.bounded k hk) h⟩

private theorem Delta.trans (d : Delta a b xs n) (e : Delta b c ys n) :
    Delta a c (xs ++ ys) n := by
  refine ⟨fun k v h => e.preserve k v (d.preserve k v h), ?_, ?_, ?_⟩
  · intro k
    rw [List.mem_append, d.fresh, e.fresh]
    have := d.keep k
    have := e.keep k
    grind
  · apply d.nodup.append e.nodup
    intro k hk hk'
    exact ((d.fresh k).mp hk).2 ((e.fresh k).mp hk').1
  · intro k hk
    exact (List.mem_append.mp hk).elim (d.bounded k) (e.bounded k)

private theorem Delta.store (v : Nat) (h : a n = none) :
    Delta a (Function.update a n (some v)) [n] (n+1) := by
  refine ⟨?_, ?_, by simp, by simp⟩
  · intro k w hw
    by_cases hk : k = n
    · subst k
      simp [h] at hw
    · simp [Function.update_of_ne hk, hw]
  · intro k
    by_cases hk : k = n
    · simp [hk, h]
    · simp [hk]

/-- The erasure and accounting invariants hold for arbitrary initial entries. -/
structure Correct (price : Nat → Nat) (n : Nat) (cache : Cache) (r : Result) : Prop where
  erase : r.erase = memoizedRodCut price n cache
  delta : Delta cache r.cache r.computed (n+1)
  present : r.cache n ≠ none
  filled : cache n = none → ∀ k ≤ n, r.cache k ≠ none
  trials : r.trials = r.computed.sum
  calls : r.hits + r.computed.length = r.trials + 1

private theorem scan_spec (price : Nat → Nat) (recur : Cut n → Cache → Result)
    (ih : ∀ cut cache, Correct price (n - cut.val) cache (recur cut cache))
    (cuts : List (Cut n)) (init : Result) {i : Nat}
    (hd : Delta a init.cache init.computed n)
    (ht : init.trials = init.computed.sum + i)
    (hh : init.hits + init.computed.length = init.trials) :
    let r := scan price recur cuts init
    r.erase = memoizedRodCutFold price n init.revenue init.cache cuts ∧
    Delta a r.cache r.computed n ∧
    (∀ k, init.cache k ≠ none → r.cache k ≠ none) ∧
    (∀ cut ∈ cuts, r.cache (n - cut.val) ≠ none) ∧
    r.trials = r.computed.sum + i + cuts.length ∧
    r.hits + r.computed.length = r.trials := by
  induction cuts generalizing init i with
  | nil =>
    exact ⟨rfl, hd, fun _ h => h, by simp, ht, hh⟩
  | cons cut cuts step =>
    let sub := recur cut init.cache
    let next := advance (price cut.val) init sub
    have spec : Correct price (n - cut.val) init.cache sub := ih cut _
    have dn : Delta a next.cache next.computed n :=
      hd.trans (spec.delta.weaken (by omega))
    have tt : next.trials = next.computed.sum + (i+1) := by
      simp only [next, advance, List.sum_append, spec.trials, ht]
      omega
    have hn : next.hits + next.computed.length = next.trials := by
      simp only [next, advance, List.length_append]
      have := spec.calls
      omega
    obtain ⟨he, de, hk, hp, te, ce⟩ := step next dn tt hn
    refine ⟨?_, de, fun k h => hk k (spec.delta.keep _ h), ?_, ?_, ce⟩
    · change (scan price recur cuts next).erase = _
      rw [he]
      unfold memoizedRodCutFold
      simp only [List.foldl_cons, ← spec.erase]
      rfl
    · intro k hkm
      rcases List.mem_cons.mp hkm with rfl | hmem
      · exact hk _ spec.present
      · exact hp _ hmem
    · change (scan price recur cuts next).trials = (scan price recur cuts next).computed.sum + i +
        (cut :: cuts).length
      rw [te, List.length_cons]
      omega

/-- A hit neither calls a subproblem nor evaluates a candidate. -/
theorem warm (price : Nat → Nat) (cache : Cache) (h : cache n = some v) :
    execute price n cache = ⟨v, cache, 1, [], 0⟩ := by
  rw [execute, h]

theorem execute_correct (price : Nat → Nat) (n : Nat) (cache : Cache) :
    Correct price n cache (execute price n cache) := by
  induction n using Nat.strong_induction_on generalizing cache with
  | h n ih =>
    cases h : cache n with
    | some v =>
      rw [warm price cache h]
      exact ⟨by rw [memoizedRodCut, h]; rfl, .refl _ _, by simp [h], by simp [h], rfl, rfl⟩
    | none =>
      let recCall := fun cut : Cut n => execute price (n - cut.val)
      let cuts := rodCutCandidatesBounded n
      let r := scan price recCall cuts (start cache)
      have hi : ∀ cut c, Correct price (n - cut.val) c (recCall cut c) :=
        fun cut c => ih _ (by omega) c
      obtain ⟨he, hd, _, hp, ht, hc⟩ :=
        scan_spec (i := 0) price recCall hi cuts (start cache) (Delta.refl _ _) rfl rfl
      have hnew : r.cache n = none := by
        by_contra hn
        have := hd.bounded n ((hd.fresh n).mpr ⟨h, hn⟩)
        omega
      rw [execute, h]
      change Correct price n cache (finish n r)
      refine ⟨?_, ?_, by simp [finish], ?_, ?_, ?_⟩
      · apply Prod.ext
        · rw [memoizedRodCut_none_fst h]
          change r.erase.1 = _
          exact congrArg Prod.fst he
        · rw [memoizedRodCut_none_snd h]
          change Function.update r.cache n (some r.revenue) =
            Function.update (memoizedRodCutFold price n 0 cache cuts).2 n
              (some (memoizedRodCutFold price n 0 cache cuts).1)
          change r.erase = memoizedRodCutFold price n 0 cache cuts at he
          rw [← he]
          rfl
      · exact (hd.weaken (Nat.le_succ _)).trans (Delta.store _ hnew)
      · intro _ k hk
        by_cases eq : k = n
        · simp [finish, eq]
        · have hm : n - k ∈ (rodCutCandidatesBounded n).map Subtype.val := by
            rw [rodCutCandidatesBounded_map_val, mem_rodCutCandidates, Finset.mem_Icc]
            omega
          obtain ⟨cut, hcut, hv⟩ := List.mem_map.mp hm
          have hs := hp cut hcut
          rw [show n - cut.val = k by omega] at hs
          simpa [finish, eq] using hs
      · have hl : cuts.length = n := by simp [cuts, rodCutCandidatesBounded]
        simp only [finish, List.sum_append, List.sum_singleton]
        simpa [hl] using ht
      · simp only [finish, List.length_append, List.length_singleton, ← Nat.add_assoc]
        rw [show r.hits + r.computed.length = r.trials from hc]

/-- Every length up to the requested one is computed once on an empty cache. -/
theorem cold_lengths (price : Nat → Nat) (n : Nat) :
    (execute price n (fun _ => none)).computed.Perm (List.range (n+1)) := by
  have spec := execute_correct price n (fun _ => none)
  apply (List.perm_ext_iff_of_nodup spec.delta.nodup List.nodup_range).mpr
  intro k
  rw [List.mem_range]
  exact ⟨spec.delta.bounded k, fun hk =>
    (spec.delta.fresh k).mpr ⟨rfl, spec.filled rfl k (by omega)⟩⟩

theorem cold_counts (price : Nat → Nat) (n : Nat) :
    let r := execute price n (fun _ => none)
    r.computed.length = n + 1 ∧ r.trials = n * (n + 1) / 2 ∧
    r.hits + n = n * (n + 1) / 2 := by
  have hp := cold_lengths price n
  have spec := execute_correct price n (fun _ => none)
  have hl := hp.length_eq.trans List.length_range
  have hs : (List.range (n+1)).sum = n * (n+1) / 2 := by
    have h := List.sum_toFinset (fun i : Nat => i) (List.nodup_range (n := n+1))
    rw [List.toFinset_range, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm] at h
    simpa using h.symm
  have ht := spec.trials.trans (hp.sum_eq.trans hs)
  refine ⟨hl, ht, ?_⟩
  have := spec.calls
  omega

end CLRS.Chapter15.MemoTrace
