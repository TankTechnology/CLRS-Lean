import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.IndexedQuicksort
import CLRSLean.Probability.Traces

/-!
# Expectation of the indexed quicksort counter

The pivot law is uniform over offsets. On a segment with distinct keys the
partition's left length is a permutation of these offsets. After the left
recursion the right segment is unchanged, so its conditional expected cost
depends only on its length. Averaging both recursive calls gives CLRS (7.4).
-/

namespace CLRS.Chapter07.Indexed

variable {a : Array Nat} {lo n : Nat}

/-- Different pivot keys induce strictly ordered left lengths. The extra
occurrence in the larger left region is the smaller pivot itself. -/
private theorem left_length_lt {u v : Nat} {l₁ r₁ l₂ r₂ xs : List Nat}
    (hd : xs.Nodup) (h₁ : (l₁ ++ u :: r₁).Perm xs) (h₂ : (l₂ ++ v :: r₂).Perm xs)
    (hl : AllLeUpper l₁ u) (hr : AllGt v r₂) (hlt : u < v) : l₁.length < l₂.length := by
  have hnd := List.nodup_append.mp (h₁.nodup_iff.mpr hd)
  have hcons : (u :: l₁).Nodup :=
    List.nodup_cons.mpr ⟨fun hu => hnd.2.2 u hu u (by simp) rfl, hnd.1⟩
  suffices (u :: l₁) ⊆ l₂ from (hcons.subperm this).length_le
  intro x hx
  have hle : x ≤ u := by
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_rfl
    · exact hl _ h
  have hm : x ∈ l₁ ++ u :: r₁ := by
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    tauto
  have := h₂.mem_iff.mpr (h₁.mem_iff.mp hm)
  rcases List.mem_append.mp this with h | h
  · exact h
  · rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := hr x h
      omega

/-- The rank produced by the actual indexed execution. -/
def pivotRank (hb : lo + n ≤ a.size) (i : Fin n) : Fin n :=
  ⟨(partition a lo n hb i).pivotIndex - lo, by
    have h := (partition_spec hb i).upper
    have := i.isLt
    omega⟩

/-- Uniformly choosing an offset gives each rank exactly one preimage. -/
theorem pivotRank_bijective (hb : lo + n ≤ a.size) (hd : (segment a lo n).Nodup) :
    Function.Bijective (pivotRank hb) := by
  have hlt (i j : Fin n) (h : a[lo + i.val]'(by omega) < a[lo + j.val]'(by omega)) :
      (pivotRank hb i).val < (pivotRank hb j).val := by
    have hi := partition_spec hb i
    have hj := partition_spec hb j
    have hlen (k : Fin n) :
        (segment (partition a lo n hb k).array lo ((partition a lo n hb k).pivotIndex - lo)).length =
          (pivotRank hb k).val := by
      apply length_segment
      rw [(partition_spec hb k).perm.size_eq]
      have := (partition_spec hb k).upper
      omega
    rw [← hlen, ← hlen j]
    exact left_length_lt hd hi.decompose hj.decompose hi.left hj.right h
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  have he : a[lo + i.val]'(by omega) = a[lo + j.val]'(by omega) := by
    rcases lt_trichotomy (a[lo + i.val]'(by omega)) (a[lo + j.val]'(by omega)) with h | h | h
    · exact False.elim ((hlt i j h).ne (congrArg Fin.val hij))
    · exact h
    · exact False.elim ((hlt j i h).ne (congrArg Fin.val hij.symm))
  have hi : i.val < (segment a lo n).length := by rw [length_segment hb]; exact i.isLt
  have hj : j.val < (segment a lo n).length := by rw [length_segment hb]; exact j.isLt
  apply Fin.ext
  rw [← hd.getElem_inj_iff (hi := hi) (hj := hj)]
  simpa only [segment, List.getElem_take, List.getElem_drop, Array.getElem_toList] using he

private theorem average_cost (hn : 2 ≤ n) {f : Fin n → Fin n} (hf : Function.Bijective f) :
    (∑ i, (((n - 1 : Nat) : ℚ) + expectedComparisons (f i).val +
      expectedComparisons (n - 1 - (f i).val))) / n = expectedComparisons n := by
  let g (k : Nat) := ((n - 1 : Nat) : ℚ) + expectedComparisons k + expectedComparisons (n - 1 - k)
  have hs : (∑ i, g (f i).val) = ∑ k ∈ Finset.range n, g k :=
    ((Equiv.ofBijective _ hf).sum_comp (fun i => g i.val)).trans (Fin.sum_univ_eq_sum_range g n)
  change (∑ i, g (f i).val) / n = _
  rw [hs, expectedComparisons_recurrence n (by omega)]
  simp only [g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_reflect, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp
  ring

/-- Averaging cannot improve the all-equal case. -/
theorem mean_equal_keys (v : Nat) (hb : lo + n ≤ a.size)
    (he : segment a lo n = List.replicate n v) :
    (program n a lo n).mean (fun o => o.comparisons) = (n * (n - 1) : Nat) / (2 : ℚ) := by
  refine Eq.trans ?_ ((program n a lo n).mean_const _)
  apply (program_correct n le_rfl hb).mean_congr
  intro o ho
  have hc := ho.equalKeys v (by
    intro y hy
    rw [he] at hy
    exact (List.mem_replicate.mp hy).2)
  have heq : o.comparisons * 2 = n * (n - 1) := by
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [eq_div_iff (by norm_num)]
  exact_mod_cast heq

private theorem mean_combine (p : LomutoResult) (l : Result) (t : Choices Result) :
    (t.bind (fun r => .done (combine p l r))).mean (fun o => o.comparisons) =
      (p.comparisons : ℚ) + l.comparisons + t.mean (fun r => r.comparisons) := by
  rw [Choices.mean_bind]
  simp only [Choices.mean, combine, Nat.cast_add]
  exact Choices.mean_add_const _ _ _

private theorem mean_partition {x : Nat} {p : LomutoResult} (h : Split a lo n x p)
    (hb : lo + n ≤ a.size) (hd : (segment a lo n).Nodup) {fuel : Nat} (hf : n ≤ fuel + 1)
    (ih : ∀ {b : Array Nat} {s m : Nat}, m ≤ fuel → s + m ≤ b.size →
      (segment b s m).Nodup →
      (program fuel b s m).mean (fun o => o.comparisons) = expectedComparisons m) :
    ((program fuel p.array lo (p.pivotIndex - lo)).bind fun l =>
      (program fuel l.array (p.pivotIndex + 1) (lo + n - (p.pivotIndex + 1))).bind
        fun r => .done (combine p l r)).mean (fun o => o.comparisons) =
      ((n - 1 : Nat) : ℚ) + expectedComparisons (p.pivotIndex - lo) +
        expectedComparisons (n - 1 - (p.pivotIndex - lo)) := by
  let nl := p.pivotIndex - lo
  let nr := lo + n - (p.pivotIndex + 1)
  have := h.lower
  have := h.upper
  have := h.perm.size_eq
  have nd := List.nodup_append.mp (h.decompose.nodup_iff.mpr hd)
  have ls := program_correct (a := p.array) (lo := lo) (n := nl) fuel (by omega) (by omega)
  have hl := ih (by omega) (by omega) nd.1
  have hr (l : Result) (hl : Spec p.array lo nl l) :
      (program fuel l.array (p.pivotIndex + 1) nr).mean (fun o => o.comparisons) =
        expectedComparisons nr := by
    have := hl.perm.size_eq
    apply ih (by omega) (by omega)
    rw [hl.frame.disjoint (.inr (by omega))]
    exact (List.nodup_cons.mp nd.2.1).2
  rw [Choices.mean_bind]
  refine (ls.mean_congr (g := fun l =>
    ((p.comparisons : ℚ) + expectedComparisons nr) + l.comparisons) ?_).trans ?_
  · intro l hspec
    rw [mean_combine, hr l hspec]
    ring
  · rw [Choices.mean_add_const, hl, h.comparisons,
      show nr = n - 1 - (p.pivotIndex - lo) by omega]
    ring

/-- The actual counter satisfies the closed form. Distinctness is local to
the sorted interval and there is no distributional assumption on its order. -/
theorem program_mean_comparisons (fuel : Nat) (hf : n ≤ fuel) (hb : lo + n ≤ a.size)
    (hd : (segment a lo n).Nodup) :
    (program fuel a lo n).mean (fun o => o.comparisons) = expectedComparisons n := by
  induction fuel generalizing a lo n with
  | zero =>
    have hn : n = 0 := by omega
    simp [program, Choices.mean, hn, expectedComparisons_zero]
  | succ fuel ih =>
    rw [program]
    split
    · rename_i h
      rw [Choices.mean]
      refine Eq.trans ?_ (average_cost h.1 (pivotRank_bijective hb hd))
      refine congrArg (· / (n : ℚ)) (Finset.sum_congr rfl fun i _ => ?_)
      exact mean_partition (partition_spec hb i) hb hd hf ih
    · have hn : n ≤ 1 := by omega
      interval_cases n <;> simp [Choices.mean, expectedComparisons_zero, expectedComparisons_one]

/-- Real expected key comparisons on an entire array. -/
noncomputable def expectedCost (a : Array Nat) : ℝ :=
  ((program a.size a 0 a.size).mean (fun o => o.comparisons) : ℚ)

theorem expectedCost_eq (hd : a.toList.Nodup) : expectedCost a = expectedComparisonsReal a.size := by
  unfold expectedCost expectedComparisonsReal
  rw [program_mean_comparisons _ le_rfl (by omega) (by simp only [segment, List.drop_zero]; exact hd.take)]

/-- Any family of distinct-key arrays indexed by size has the CLRS asymptotic. -/
theorem expectedCost_isBigTheta_nlogn (arrays : Nat → Array Nat)
    (hs : ∀ k, (arrays k).size = k) (hd : ∀ k, (arrays k).toList.Nodup) :
    Chapter03.isBigTheta (fun k => expectedCost (arrays k))
      (fun k : Nat => (k : ℝ) * Real.log (k : ℝ)) := by
  have he : (fun k => expectedCost (arrays k)) = expectedComparisonsReal := by
    funext k
    rw [expectedCost_eq (hd k), hs]
  rw [he]
  exact expectedComparisons_isBigTheta_nlogn

/-- The weighted sum over completed, replayable runs equals the distinct-key
comparison formula. Repeated paths to the same result retain their own mass. -/
theorem trace_comparisons (fuel : Nat) (hf : n ≤ fuel) (hb : lo + n ≤ a.size)
    (hd : (segment a lo n).Nodup) :
    (program fuel a lo n).expectation (fun o => o.comparisons) = expectedComparisons n := by
  rw [Probability.Choices.expectation_eq_mean, program_mean_comparisons fuel hf hb hd]

end CLRS.Chapter07.Indexed
