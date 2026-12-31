import CLRSLean.Experiments.Trace
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.Multiplicity

/-!
# Quicksort driven by finite words

Each partition consumes the next word and uses its residue modulo the
current interval length. Both recursive calls share the same tape in
execution order. A short tape fails at the first unsatisfied request.

A tape with at least n − 1 words always suffices. Under the uniform law
on whole tapes, reduction modulo each pivot arity is unbiased when every
arity divides the alphabet size. The mean proof counts unused suffixes
and therefore allows paths of different lengths. No generator or machine
word distribution is assumed to satisfy this hypothesis.
-/

namespace CLRS.Experiments.QuickTape

open Probability Chapter07.Indexed

variable {α β : Type} {a : Array Nat} {lo n k b m : Nat}

/-- Draw only when the current branch asks for a pivot. -/
def run : List Nat → Choices α → Option (Recorded α Draw)
  | _, .done x => some ⟨x,[]⟩
  | [], .pick .. => none
  | w::ws, .pick n hn next =>
    let i : Fin n := ⟨w % n, Nat.mod_lt _ hn⟩
    (run ws (next i)).map fun r => ⟨r.result, ⟨n,i⟩ :: r.events⟩

/-- An upper bound on both the arity and the number of remaining requests. -/
def Budget (b k : Nat) : Choices α → Prop
  | .done _ => True
  | .pick n _ next => n ≤ b ∧ 0 < k ∧ ∀ i, Budget b (k-1) (next i)

private theorem Budget.mono {t : Choices α} {j : Nat} (h : Budget b k t) (hle : k ≤ j) :
    Budget b j t := by
  induction t generalizing k j with
  | done => trivial
  | pick n hn next ih =>
    rw [Budget] at h ⊢
    exact ⟨h.1,by omega, fun i => ih i (h.2.2 i) (by omega)⟩

private theorem Budget.bind {t : Choices α} {f : α → Choices β} {j : Nat}
    (h : Budget b k t) (hf : ∀ x, Budget b j (f x)) :
    Budget b (k+j) (t.bind f) := by
  induction t generalizing k with
  | done x => exact (hf x).mono (Nat.le_add_left _ _)
  | pick n hn next ih =>
    rw [Budget] at h
    rw [Choices.bind,Budget]
    exact ⟨h.1,by omega, fun i => (ih i (h.2.2 i)).mono (by omega)⟩

/-- Even a degenerate partition removes one position permanently. -/
theorem program_budget (fuel : Nat) (hn : n ≤ b) :
    Budget b (n-1) (program fuel a lo n) := by
  induction fuel generalizing a lo n with
  | zero => trivial
  | succ fuel ih =>
    rw [program]
    split
    · rename_i h
      rw [Budget]
      refine ⟨hn,by omega,?_⟩
      intro i
      let p := partition a lo n h.2 i
      have hs : Chapter07.Indexed.Split a lo n _ p := partition_spec h.2 i
      have := hs.lower
      have := hs.upper
      let l := p.pivotIndex - lo
      let r := lo + n - (p.pivotIndex+1)
      have hl := ih (a := p.array) (lo := lo) (n := l) (by omega)
      refine Budget.mono (k := l-1 + (r-1 + 0)) (hl.bind ?_) (by omega)
      intro left
      have hr := ih (a := left.array) (lo := p.pivotIndex+1) (n := r) (by omega)
      exact hr.bind (fun _ => trivial)
    · trivial

theorem sufficient {t : Choices α} (h : Budget b k t) (ws : List Nat)
    (hw : k ≤ ws.length) : (run ws t).isSome := by
  induction t generalizing k ws with
  | done => simp [run]
  | pick n hn next ih =>
    rw [Budget] at h
    cases ws with
    | nil => simp at hw; omega
    | cons w ws =>
      rw [run,Option.isSome_map]
      simp only [List.length_cons] at hw
      exact ih _ (h.2.2 _) ws (by omega)

/-- A completed run is a genuine leaf. Its event count measures the words used. -/
theorem run_spec {t : Choices α} {p : α → Prop} {ws : List Nat} {out : Recorded α Draw}
    (hb : Budget b k t) (hp : t.All p) (hr : run ws t = some out) :
    p out.result ∧ out.events.length ≤ k ∧ out.events.length ≤ ws.length := by
  induction t generalizing k ws out with
  | done x =>
    simp [run] at hr
    subst out
    exact ⟨hp,Nat.zero_le _,Nat.zero_le _⟩
  | pick n hn next ih =>
    rw [Budget] at hb
    rw [Choices.All] at hp
    cases ws with
    | nil => simp [run] at hr
    | cons w ws =>
      rw [run,Option.map_eq_some_iff] at hr
      obtain ⟨r,hr,rfl⟩ := hr
      obtain ⟨hp,hk,hw⟩ := ih _ (hb.2.2 _) (hp _) hr
      simp only [List.length_cons]
      exact ⟨hp,by omega,by omega⟩

/-- Run Chapter 7's indexed partitioner on the entire input array. -/
def sort (a : Array Nat) (ws : List Nat) : Option (Recorded Result Draw) :=
  run ws (program a.size a 0 a.size)

/-- Extend a finite tape to a schedule. A successful run never reaches
the arbitrary default in the extension. -/
def schedule (ws : List Nat) : Schedule :=
  fun k n hn => ⟨ws[k]?.getD 0 % n,Nat.mod_lt _ hn⟩

private theorem run_record {t : Choices α} {out : Recorded α Draw}
    (ws : List Nat) (k : Nat) (hr : run (ws.drop k) t = some out) :
    out = recordDraws (schedule ws) k t := by
  induction t generalizing k out with
  | done x =>
    simp [run] at hr
    exact hr.symm
  | pick n hn next ih =>
    cases hw : ws.drop k with
    | nil => simp [hw,run] at hr
    | cons w tail =>
      have he : ws[k]? = some w := by
        have hv : (ws.drop k)[0]? = some w := by rw [hw]; rfl
        simpa [List.getElem?_drop] using hv
      have ht : ws.drop (k+1) = tail := by rw [← List.drop_drop,hw]; rfl
      rw [hw,run,Option.map_eq_some_iff] at hr
      obtain ⟨r,hr,rfl⟩ := hr
      have h := ih ⟨w % n,Nat.mod_lt _ hn⟩ (k+1) (out := r) (by rw [ht]; exact hr)
      have hs : schedule ws k n hn = ⟨w % n,Nat.mod_lt _ hn⟩ := by simp [schedule,he]
      rw [h,recordDraws,hs]

/-- Erasing the tape adapter preserves every draw and both original counters. -/
theorem sort_erase {ws : List Nat} {out : Recorded Result Draw}
    (hr : sort a ws = some out) :
    out = recordDraws (schedule ws) 0 (program a.size a 0 a.size) ∧
    out.result = Chapter07.Indexed.sort (schedule ws) a 0 a.size (by simp) := by
  have h := run_record (t := program a.size a 0 a.size) ws 0 (out := out)
    (by rw [List.drop_zero]; exact hr)
  exact ⟨h, by rw [h,recordDraws_erase]; rfl⟩

theorem sort_sufficient (a : Array Nat) (ws : List Nat) (hw : a.size-1 ≤ ws.length) :
    (sort a ws).isSome :=
  sufficient (program_budget a.size le_rfl) ws hw

theorem sort_correct {ws : List Nat} {out : Recorded Result Draw}
    (hr : sort a ws = some out) :
    Spec a 0 a.size out.result ∧ out.events.length ≤ a.size-1 ∧
    out.events.length ≤ ws.length :=
  run_spec (program_budget a.size le_rfl) (program_correct a.size le_rfl (by simp)) hr

/-- Average over all length-k lists with entries in the range from zero
to m − 1, including words left unused by a short path. -/
def tapeMean (m k : Nat) (f : List Nat → ℚ) : ℚ :=
  (∑ ws : Fin k → Fin m, f (List.ofFn fun i => (ws i).val)) / (m : ℚ) ^ k

private theorem tapeMean_succ (f : List Nat → ℚ) :
    tapeMean m (k+1) f =
      (∑ w : Fin m, tapeMean m k (fun ws => f (w.val :: ws))) / m := by
  have he := Fintype.sum_equiv (Fin.consEquiv (n := k) fun _ => Fin m)
    (fun p => f (p.1.val :: List.ofFn fun i => (p.2 i).val))
    (fun ws => f (List.ofFn fun i => (ws i).val))
    (by intro p; simp [List.ofFn_succ])
  simp only [tapeMean,← he,Fintype.sum_prod_type,pow_succ,← div_div]
  rw [Finset.sum_div]

/-- A reduction modulo n is balanced for any positive multiple of n. -/
theorem mean_mod (hm : 0 < m) (hn : 0 < n) (hd : n ∣ m) (f : Fin n → ℚ) :
    (∑ w : Fin m, f ⟨w.val % n, Nat.mod_lt _ hn⟩) / m = (∑ i, f i) / n := by
  obtain ⟨q,hq⟩ := hd
  rw [Nat.mul_comm] at hq
  subst m
  have hp : 0 < q := Nat.pos_of_mul_pos_right hm
  have he := Fintype.sum_equiv (finProdFinEquiv (m := q) (n := n))
    (fun p => f p.2)
    (fun w => f ⟨w.val % n, Nat.mod_lt _ hn⟩) (by
      intro p
      congr 1
      ext
      simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt])
  rw [← he,Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp.ne')]

/-- Project a statistic of the result, assigning zero to a missing output.
Under the budget in the mean theorem the missing case is unreachable. -/
def score (f : α → ℚ) (r : Option (Recorded α Draw)) : ℚ :=
  (r.map fun out => f out.result).getD 0

theorem run_mean {t : Choices α} (hb : Budget b k t)
    (hm : 0 < m) (hd : ∀ j, 0 < j → j ≤ b → j ∣ m) (f : α → ℚ) :
    tapeMean m k (fun ws => score f (run ws t)) = t.mean f := by
  induction t generalizing k with
  | done x =>
    have hp : (m : ℚ)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
    simp [tapeMean,run,score,Choices.mean,mul_div_cancel_left₀ _ hp]
  | pick n hn next ih =>
    rw [Budget] at hb
    cases k with
    | zero => omega
    | succ k =>
      rw [tapeMean_succ,Choices.mean]
      refine Eq.trans ?_ (mean_mod hm hn (hd _ hn hb.1) fun i => (next i).mean f)
      refine congrArg (· / (m : ℚ)) (Finset.sum_congr rfl fun w _ => ?_)
      simpa [run,score,Function.comp_def] using
        ih ⟨w.val % n,Nat.mod_lt _ hn⟩ (hb.2.2 _)

/-- Generic transfer for the array, comparisons, swaps or any other statistic
of Chapter 7's result. Larger tapes produce the same mean. -/
theorem sort_mean (a : Array Nat) (hk : a.size-1 ≤ k)
    (hm : 0 < m) (hd : ∀ j, 0 < j → j ≤ a.size → j ∣ m) (f : Result → ℚ) :
    tapeMean m k (fun ws => score f (sort a ws)) =
      (program a.size a 0 a.size).mean f :=
  run_mean ((program_budget a.size le_rfl).mono hk) hm hd f

/-- With duplicate keys the mean depends on their multiplicities. -/
theorem mean_by_key (a : Array Nat) (hk : a.size-1 ≤ k)
    (hm : 0 < m) (hd : ∀ j, 0 < j → j ≤ a.size → j ∣ m) :
    tapeMean m k (fun ws => score (fun r => r.comparisons) (sort a ws)) =
      keyMean a.size a.toList := by
  rw [sort_mean a hk hm hd, program_mean_by_key a.size le_rfl (by simp)]
  rw [Chapter07.Indexed.segment,List.drop_zero,List.take_of_length_le (by simp)]

/-- For distinct keys the same mean gives the CLRS comparison formula. -/
theorem mean_distinct (a : Array Nat) (hk : a.size-1 ≤ k)
    (hm : 0 < m) (hd : ∀ j, 0 < j → j ≤ a.size → j ∣ m) (ha : a.toList.Nodup) :
    tapeMean m k (fun ws => score (fun r => r.comparisons) (sort a ws)) =
      Chapter07.expectedComparisons a.size := by
  rw [sort_mean a hk hm hd,program_mean_comparisons a.size le_rfl (by simp)]
  simp only [Chapter07.Indexed.segment,List.drop_zero]
  exact ha.take

/-! ## Sampling from fixed-width words

Use one acceptance threshold for the entire input and reserve n − 1
accepted words before sorting. Otherwise a short tape would be more likely
to finish branches that use fewer pivots, biasing the observed successes.
-/

/-- The least common multiple of the possible pivot arities. -/
def cutoff : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (cutoff n) (n+1)

theorem cutoff_pos (n : Nat) : 0 < cutoff n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

theorem dvd_cutoff (n j : Nat) (hj : 0 < j) (hle : j ≤ n) : j ∣ cutoff n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cutoff]
    by_cases he : j = n+1
    · subst j
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

/-- Number of possible values of one raw word. -/
def capacity (n : Nat) : Nat := 2 ^ Nat.clog 2 (cutoff n)

/-- At least half the raw words pass, even if the threshold is not a power of two. -/
theorem capacity_bounds (n : Nat) :
    cutoff n ≤ capacity n ∧ capacity n < 2 * cutoff n := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have hp := cutoff_pos n
  unfold capacity
  by_cases h : 1 < cutoff n
  · have hm := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
    have he : Nat.clog 2 (cutoff n) = (Nat.clog 2 (cutoff n)).pred + 1 := by
      have := Nat.clog_pos (b := 2) (by decide) h
      exact (Nat.succ_pred_eq_of_pos this).symm
    conv => lhs; rw [he,pow_succ]
    omega
  · rw [show cutoff n = 1 by omega]
    decide

/-- Discard words outside the accepted range. An insufficient tape yields no output. -/
def collect (m : Nat) : Nat → List Nat → Option (List Nat)
  | 0, _ => some []
  | _+1, [] => none
  | k+1, w::ws =>
    if w < m then (collect m k ws).map (w :: ·)
    else collect m (k+1) ws

theorem collect_length {ws xs : List Nat} (h : collect m k ws = some xs) :
    xs.length = k := by
  induction ws generalizing k xs with
  | nil => cases k <;> simp_all [collect]
  | cons w ws ih =>
    cases k with
    | zero => simp [collect] at h; simp [← h]
    | succ k =>
      rw [collect] at h
      split at h
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨ys,hy,rfl⟩ := h
        simp [ih hy]
      · exact ih h

private def sampleValue (m k : Nat) (f : List Nat → ℚ) (ws : List Nat) : ℚ :=
  ((collect m k ws).map f).getD 0

/-- Probability of collecting k accepted words from r independent raw draws. -/
def successRate (m cap : Nat) : Nat → Nat → ℚ
  | 0, _ => 1
  | _+1, 0 => 0
  | k+1, r+1 =>
    (m * successRate m cap k r + (cap - m : Nat) * successRate m cap (k+1) r) / cap

private theorem collect_mean {cap : Nat} (hm : 0 < m) (hc : m ≤ cap)
    (k r : Nat) (f : List Nat → ℚ) :
    tapeMean cap r (sampleValue m k f) =
      successRate m cap k r * tapeMean m k f := by
  induction r generalizing k f with
  | zero =>
    cases k <;> simp [tapeMean,sampleValue,collect,successRate]
  | succ r ih =>
    cases k with
    | zero =>
      have hp : (cap : ℚ) ^ (r+1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      simp [tapeMean,sampleValue,collect,successRate,mul_div_cancel_left₀ _ hp]
    | succ k =>
      let value := fun w => tapeMean cap r (fun ws => sampleValue m (k+1) f (w::ws))
      have h₁ : (∑ w ∈ Finset.range m, value w) =
          successRate m cap k r * ∑ w : Fin m,
            tapeMean m k (fun ws => f (w.val::ws)) := by
        rw [Finset.mul_sum,Fin.sum_univ_eq_sum_range
          (fun w => successRate m cap k r * tapeMean m k (fun ws => f (w::ws)))]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw := Finset.mem_range.mp hw
        rw [← ih]
        apply congrArg (tapeMean cap r)
        funext ws
        simp [sampleValue,collect,hw,Function.comp_def]
      have h₂ : (∑ w ∈ Finset.Ico m cap, value w) =
          (cap-m : Nat) * (successRate m cap (k+1) r * tapeMean m (k+1) f) := by
        rw [Finset.sum_congr rfl (g := fun _ => successRate m cap (k+1) r *
          tapeMean m (k+1) f) fun w hw => ?_,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
        have hw := not_lt.mpr (Finset.mem_Ico.mp hw).1
        rw [← ih]
        apply congrArg (tapeMean cap r)
        funext ws
        simp [sampleValue,collect,hw]
      rw [tapeMean_succ,Fin.sum_univ_eq_sum_range value,
        ← Finset.sum_range_add_sum_Ico value hc,h₁,h₂,successRate,tapeMean_succ (m := m)]
      have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hc' : (cap : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp

/-- Reserve the full pivot budget before starting the array execution. -/
def sample (a : Array Nat) (raw : List Nat) : Option (Recorded Result Draw) :=
  (collect (cutoff a.size) (a.size-1) raw).bind (sort a)

theorem sample_erase {raw : List Nat} {out : Recorded Result Draw}
    (hr : sample a raw = some out) :
    ∃ ws, collect (cutoff a.size) (a.size-1) raw = some ws ∧
      out = recordDraws (schedule ws) 0 (program a.size a 0 a.size) ∧
      out.result = Chapter07.Indexed.sort (schedule ws) a 0 a.size (by simp) := by
  obtain ⟨ws,hw,hs⟩ := Option.bind_eq_some_iff.mp hr
  exact ⟨ws,hw,sort_erase hs⟩

theorem sample_correct {raw : List Nat} {out : Recorded Result Draw}
    (hr : sample a raw = some out) :
    Spec a 0 a.size out.result ∧ out.events.length ≤ a.size-1 := by
  obtain ⟨ws,_,hs⟩ := Option.bind_eq_some_iff.mp hr
  exact ⟨(sort_correct hs).1,(sort_correct hs).2.1⟩

/-- Exhaustion depends only on the constant threshold and the tape.
Every array of the same size has exactly the same successful inputs. -/
theorem sample_success (a : Array Nat) (raw : List Nat) :
    (sample a raw).isSome = (collect (cutoff a.size) (a.size-1) raw).isSome := by
  unfold sample
  cases h : collect (cutoff a.size) (a.size-1) raw with
  | none => rfl
  | some ws => exact sort_sufficient a ws (collect_length h).ge

/-- Unnormalized expectation over the entire raw tape, including failures. -/
theorem sample_mean (a : Array Nat) (r : Nat) (f : Result → ℚ) :
    tapeMean (capacity a.size) r (fun raw => score f (sample a raw)) =
    successRate (cutoff a.size) (capacity a.size) (a.size-1) r *
      (program a.size a 0 a.size).mean f := by
  rw [← sort_mean a (le_refl (a.size-1)) (cutoff_pos _) (dvd_cutoff _)]
  rw [← collect_mean (cutoff_pos _) (capacity_bounds _).1]
  apply congrArg (tapeMean _ _)
  funext ws
  unfold sample sampleValue
  cases collect (cutoff a.size) (a.size-1) ws <;> rfl

private theorem successRate_pos {cap r : Nat} (hm : 0 < m) (hc : m ≤ cap) (hk : k ≤ r) :
    0 < successRate m cap k r := by
  have hcap : 0 < cap := by omega
  have hnonneg (s j : Nat) : 0 ≤ successRate m cap j s := by
    induction s generalizing j with
    | zero => cases j <;> simp [successRate]
    | succ s ih =>
      cases j with
      | zero => simp [successRate]
      | succ j =>
        rw [successRate]
        have h₁ := ih j
        have h₂ := ih (j+1)
        positivity
  induction r generalizing k with
  | zero => simp [successRate,show k = 0 by omega]
  | succ r ih =>
    cases k with
    | zero => simp [successRate]
    | succ k =>
      rw [successRate]
      have h₁ := ih (k := k) (by omega)
      have h₂ := hnonneg r (k+1)
      positivity

/-- The success rate is the average of the actual success indicators. -/
theorem sample_probability (a : Array Nat) (r : Nat) :
    tapeMean (capacity a.size) r (fun raw => if (sample a raw).isSome then 1 else 0) =
      successRate (cutoff a.size) (capacity a.size) (a.size-1) r := by
  have h := sample_mean a r (fun _ => 1)
  rw [Choices.mean_const,mul_one] at h
  rw [← h]
  apply congrArg (tapeMean _ _)
  funext raw
  cases sample a raw <;> rfl

/-- Conditional on successful reservation, averaging any observed statistic
over equally likely fixed-width tapes reproduces the chapter law. -/
theorem conditional_mean (a : Array Nat) (r : Nat) (hr : a.size-1 ≤ r) (f : Result → ℚ) :
    tapeMean (capacity a.size) r (fun raw => score f (sample a raw)) /
      tapeMean (capacity a.size) r (fun raw => if (sample a raw).isSome then 1 else 0) =
        (program a.size a 0 a.size).mean f := by
  rw [sample_mean,sample_probability,mul_div_cancel_left₀ _ (ne_of_gt
    (successRate_pos (cutoff_pos _) (capacity_bounds _).1 hr))]

end CLRS.Experiments.QuickTape
