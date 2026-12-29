import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.IndexedExpectation

/-!
# Quicksort comparison counts with arbitrary multiplicities

Choosing an offset is equivalent to sampling a key with weight equal to
its multiplicity. Remove exactly the pivot occurrence, then send every
remaining tie to the left. The two recursive costs depend only on the
resulting multisets, including after the left run has modified the array.
-/

namespace CLRS.Chapter07.Indexed

/-- A chosen pivot removes exactly one copy of its key. -/
def leftKeys (xs : List Nat) (x : Nat) :=
  (xs.erase x).filter (fun y => decide (y ≤ x))

def rightKeys (xs : List Nat) (x : Nat) :=
  (xs.erase x).filter (fun y => decide (x < y))

/-- Average over occurrences, so keys need not be distinct. -/
def keyMean : Nat → List Nat → ℚ
  | 0, _ => 0
  | fuel + 1, xs =>
    if 2 ≤ xs.length then
      (xs.map (fun x => ((xs.length - 1 : Nat) : ℚ) +
        keyMean fuel (leftKeys xs x) + keyMean fuel (rightKeys xs x))).sum / xs.length
    else 0

theorem keyMean_perm (fuel : Nat) {xs ys : List Nat} (hp : xs.Perm ys) :
    keyMean fuel xs = keyMean fuel ys := by
  induction fuel generalizing xs ys with
  | zero => rfl
  | succ fuel ih =>
    rw [keyMean, keyMean, hp.length_eq]
    split
    · have he (x : Nat) :
          keyMean fuel (leftKeys xs x) = keyMean fuel (leftKeys ys x) :=
        ih ((hp.erase x).filter _)
      have hg (x : Nat) :
          keyMean fuel (rightKeys xs x) = keyMean fuel (rightKeys ys x) :=
        ih ((hp.erase x).filter _)
      simp_rw [he, hg]
      exact congrArg (· / (ys.length : ℚ)) (hp.map _).sum_eq
    · rfl

private theorem partition_keys {xs l r : List Nat} {x : Nat}
    (hp : (l ++ x :: r).Perm xs) (hl : AllLeUpper l x) (hr : AllGt x r) :
    l.Perm (leftKeys xs x) ∧ r.Perm (rightKeys xs x) := by
  have h : (l ++ r).Perm (xs.erase x) := by
    have e := (List.perm_middle.symm.trans hp).erase x
    rw [List.erase_cons_head] at e
    exact e
  have hll : l.filter (fun y => decide (y ≤ x)) = l :=
    List.filter_eq_self.mpr fun y hy => decide_eq_true (hl _ hy)
  have hlr : l.filter (fun y => decide (x < y)) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy hz => (hl _ hy).not_gt (of_decide_eq_true hz)
  have hrl : r.filter (fun y => decide (y ≤ x)) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy hz => (hr _ hy).not_ge (of_decide_eq_true hz)
  have hrr : r.filter (fun y => decide (x < y)) = r :=
    List.filter_eq_self.mpr fun y hy => decide_eq_true (hr _ hy)
  constructor
  · simpa only [List.filter_append, hll, hrl, List.append_nil, leftKeys] using
      h.filter (fun y => decide (y ≤ x))
  · simpa only [List.filter_append, hlr, hrr, List.nil_append, rightKeys] using
      h.filter (fun y => decide (x < y))

variable {a : Array Nat} {lo n : Nat}

private theorem sum_offsets (hb : lo + n ≤ a.size) (g : Nat → ℚ) :
    (∑ i : Fin n, g (a[lo + i.val]'(by omega))) = ((segment a lo n).map g).sum := by
  let key := fun i : Fin n => a[lo + i.val]'(by omega)
  have hs : List.ofFn key = segment a lo n := by
    refine List.ext_getElem (by rw [List.length_ofFn, length_segment hb]) ?_
    intro i h₁ h₂
    simp only [List.getElem_ofFn, key, segment, List.getElem_take, List.getElem_drop,
      Array.getElem_toList]
  rw [← List.sum_ofFn]
  change (List.ofFn (g ∘ key)).sum = _
  rw [← List.map_ofFn, hs]

private theorem mean_branch {x : Nat} {p : LomutoResult} (h : Split a lo n x p)
    (hb : lo + n ≤ a.size) {fuel : Nat} (hf : n ≤ fuel + 1)
    (ih : ∀ {b : Array Nat} {s m : Nat}, m ≤ fuel → s + m ≤ b.size →
      (program fuel b s m).mean (fun o => o.comparisons) = keyMean fuel (segment b s m)) :
    ((program fuel p.array lo (p.pivotIndex - lo)).bind fun l =>
      (program fuel l.array (p.pivotIndex + 1) (lo + n - (p.pivotIndex + 1))).bind
        fun r => .done (combine p l r)).mean (fun o => o.comparisons) =
      ((n - 1 : Nat) : ℚ) + keyMean fuel (leftKeys (segment a lo n) x) +
        keyMean fuel (rightKeys (segment a lo n) x) := by
  let nl := p.pivotIndex - lo
  let nr := lo + n - (p.pivotIndex + 1)
  have := h.lower
  have := h.upper
  have := h.perm.size_eq
  obtain ⟨hlp,hrp⟩ := partition_keys h.decompose h.left h.right
  have ls := program_correct (a := p.array) (lo := lo) (n := nl) fuel (by omega) (by omega)
  have hl := (ih (b := p.array) (s := lo) (m := nl) (by omega) (by omega)).trans
    (keyMean_perm fuel hlp)
  have hr (l : Result) (hl : Spec p.array lo nl l) :
      (program fuel l.array (p.pivotIndex + 1) nr).mean (fun o => o.comparisons) =
        keyMean fuel (rightKeys (segment a lo n) x) := by
    have := hl.perm.size_eq
    rw [ih (by omega) (by omega), hl.frame.disjoint (.inr (by omega))]
    exact keyMean_perm fuel hrp
  rw [Choices.mean_bind]
  refine (ls.mean_congr (g := fun l =>
    ((p.comparisons : ℚ) + keyMean fuel (rightKeys (segment a lo n) x)) + l.comparisons) ?_).trans ?_
  · intro l hspec
    rw [Choices.mean_bind]
    simp only [Choices.mean, combine, Nat.cast_add]
    rw [Choices.mean_add_const, hr l hspec]
    ring
  · rw [Choices.mean_add_const, hl, h.comparisons]
    ring

/-- The live comparison counter follows the occurrence recurrence on every
valid segment, without a distinctness premise. -/
theorem program_mean_by_key (fuel : Nat) (hf : n ≤ fuel) (hb : lo + n ≤ a.size) :
    (program fuel a lo n).mean (fun o => o.comparisons) = keyMean fuel (segment a lo n) := by
  induction fuel generalizing a lo n with
  | zero => simp [program, Choices.mean, keyMean]
  | succ fuel ih =>
    rw [program, keyMean, length_segment hb]
    split
    · rename_i h
      rw [Choices.mean, if_pos h.1, ← sum_offsets hb]
      refine congrArg (· / (n : ℚ)) (Finset.sum_congr rfl fun i _ => ?_)
      exact mean_branch (partition_spec hb i) hb hf ih
    · rename_i h
      simp [Choices.mean, show ¬ 2 ≤ n by omega]

/-- Grouping by key gives each pivot its multiplicity as weight. -/
theorem program_mean_grouped (fuel : Nat) (hf : n ≤ fuel + 1)
    (hb : lo + n ≤ a.size) (hn : 2 ≤ n) :
    let xs := segment a lo n
    (program (fuel+1) a lo n).mean (fun o => o.comparisons) =
      (∑ x ∈ xs.toFinset, (xs.count x : ℚ) * (((n-1 : Nat) : ℚ) +
        keyMean fuel (leftKeys xs x) + keyMean fuel (rightKeys xs x))) / n := by
  dsimp only
  rw [program_mean_by_key _ hf hb, keyMean, length_segment hb, if_pos hn,
    Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]

/-- Moving the keys or changing exterior sentinels leaves the mean unchanged. -/
theorem mean_perm {b : Array Nat} {s : Nat} (hb : lo + n ≤ a.size) (hb' : s + n ≤ b.size)
    (hp : (segment a lo n).Perm (segment b s n)) :
    (program n a lo n).mean (fun o => o.comparisons) =
      (program n b s n).mean (fun o => o.comparisons) := by
  rw [program_mean_by_key n le_rfl hb, program_mean_by_key n le_rfl hb']
  exact keyMean_perm n hp

/-- With distinct keys the recurrence reduces to the length-only one. -/
theorem keyMean_distinct (xs : List Nat) (hd : xs.Nodup) :
    keyMean xs.length xs = expectedComparisons xs.length := by
  have hb : 0 + xs.length ≤ xs.toArray.size := by simp
  have hs : segment xs.toArray 0 xs.length = xs := by simp [segment]
  have he := program_mean_by_key xs.length le_rfl hb
  rw [hs] at he
  rw [← he]
  exact program_mean_comparisons _ le_rfl hb (by rw [hs]; exact hd)

/-- A single key of multiplicity n forces a chain of n−1 partitions. -/
theorem keyMean_constant (n v : Nat) :
    keyMean n (List.replicate n v) = (n * (n - 1) : Nat) / (2 : ℚ) := by
  let a := (List.replicate n v).toArray
  have hb : 0 + n ≤ a.size := by simp [a]
  have hs : segment a 0 n = List.replicate n v := by simp [a, segment]
  have he := program_mean_by_key n le_rfl hb
  rw [hs] at he
  exact he.symm.trans (mean_equal_keys v hb hs)

end CLRS.Chapter07.Indexed
