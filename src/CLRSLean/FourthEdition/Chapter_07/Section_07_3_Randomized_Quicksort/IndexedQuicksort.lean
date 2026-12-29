import CLRSLean.FourthEdition.Chapter_07.Section_07_1_Description_Of_Quicksort
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort

/-!
# Indexed randomized quicksort

Every nontrivial recursive call chooses an offset in its own active interval,
swaps that key to the end, and runs the indexed Lomuto scan. The right call
operates on the array returned by the left call. A schedule fixes one execution.
Averaging each fresh choice uniformly gives an exact rational expectation on
the very same executions.

Intervals use a start and a length, so both empty subproblems are representable.
Counter values include self-swaps and the exchange that selects the pivot.
-/

namespace CLRS.Chapter07.Indexed

/-! ## Finite decision trees -/

/-- A node branches over precisely the legal offsets of its current subarray. -/
inductive Choices (α : Type) where
  | done (x : α)
  | pick (n : Nat) (hn : 0 < n) (next : Fin n → Choices α)

/-- The arguments are the number of earlier draws and the current interval length. -/
abbrev Schedule := Nat → (n : Nat) → 0 < n → Fin n

namespace Choices

variable {α β : Type}

/-- Interpret the draws in execution order. -/
def run (s : Schedule) (k : Nat) : Choices α → α
  | .done x => x
  | .pick n hn next => run s (k + 1) (next (s k n hn))

/-- Continue an execution at each possible leaf, preserving earlier draws. -/
def bind (t : Choices α) (f : α → Choices β) : Choices β :=
  match t with
  | .done x => f x
  | .pick n hn next => .pick n hn fun i => (next i).bind f

/-- A postcondition on every possible result. -/
def All (t : Choices α) (p : α → Prop) : Prop :=
  match t with
  | .done x => p x
  | .pick _ _ next => ∀ i, (next i).All p

theorem All.run {t : Choices α} {p : α → Prop} (h : t.All p)
    (s : Schedule) (k : Nat) : p (t.run s k) := by
  induction t generalizing k with
  | done => exact h
  | pick n hn next ih => exact ih (s k n hn) (h _) (k + 1)

theorem All.bind {t : Choices α} {p : α → Prop} {f : α → Choices β} {q : β → Prop}
    (h : t.All p) (hf : ∀ x, p x → (f x).All q) : (t.bind f).All q := by
  induction t with
  | done x => exact hf x h
  | pick n hn next ih => exact fun i => ih i (h i)

/-- The uniform conditional law at each node gives each offset mass 1/n. -/
def mean (t : Choices α) (f : α → ℚ) : ℚ :=
  match t with
  | .done x => f x
  | .pick n _ next => (∑ i, (next i).mean f) / n

theorem mean_bind (t : Choices α) (f : α → Choices β) (g : β → ℚ) :
    (t.bind f).mean g = t.mean (fun x => (f x).mean g) := by
  induction t with
  | done => rfl
  | pick n hn next ih => simp only [bind, mean, ih]

theorem mean_add_const (t : Choices α) (f : α → ℚ) (c : ℚ) :
    t.mean (fun x => c + f x) = c + t.mean f := by
  induction t with
  | done => rfl
  | pick n hn next ih =>
    simp only [mean, ih, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem All.mean_congr {t : Choices α} {p : α → Prop} {f g : α → ℚ}
    (h : t.All p) (heq : ∀ x, p x → f x = g x) : t.mean f = t.mean g := by
  induction t with
  | done x => exact heq x h
  | pick n hn next ih =>
    rw [mean, mean]
    exact congrArg (· / (n : ℚ)) (Finset.sum_congr rfl fun i _ => ih i (h i))

end Choices

/-! ## Local reasoning on subarrays -/

def segment (a : Array Nat) (lo n : Nat) : List Nat := (a.toList.drop lo).take n

def Frame (a b : Array Nat) (lo n : Nat) : Prop :=
  ∀ k, k < lo ∨ lo + n ≤ k → b[k]? = a[k]?

variable {a b : Array Nat} {lo n : Nat}

theorem length_segment (h : lo + n ≤ a.size) : (segment a lo n).length = n := by
  simp [segment]
  omega

theorem Frame.disjoint (h : Frame a b lo n) {p m : Nat} (hd : p + m ≤ lo ∨ lo + n ≤ p) :
    segment b p m = segment a p m := by
  apply List.ext_getElem?
  intro i
  rw [segment, segment, List.getElem?_take, List.getElem?_take]
  split
  · rw [List.getElem?_drop, List.getElem?_drop, Array.getElem?_toList, Array.getElem?_toList]
    exact h _ (by omega)
  · rfl

theorem Frame.segment_perm (h : Frame a b lo n) (hp : b.Perm a) :
    (segment b lo n).Perm (segment a lo n) := by
  have hpre : b.toList.take lo = a.toList.take lo := by
    simpa [segment] using h.disjoint (p := 0) (m := lo) (.inl (by omega))
  have hsuf : b.toList.drop (lo + n) = a.toList.drop (lo + n) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_drop, List.getElem?_drop, Array.getElem?_toList, Array.getElem?_toList]
    exact h _ (.inr (by omega))
  have perm := hp.toList
  rw [← List.take_append_drop lo b.toList, ← List.take_append_drop lo a.toList,
    hpre, List.perm_append_left_iff, ← List.take_append_drop n (b.toList.drop lo),
    ← List.take_append_drop n (a.toList.drop lo), List.drop_drop, List.drop_drop,
    hsuf, List.perm_append_right_iff] at perm
  exact perm

private theorem segment_split {q x : Nat} (hl : lo ≤ q) (hr : q < lo + n)
    (hx : a[q]? = some x) :
    segment a lo n = segment a lo (q - lo) ++ x :: segment a (q + 1) (lo + n - (q + 1)) := by
  have hx' : a.toList[q]? = some x := by simpa
  obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.mp hx'
  unfold segment
  conv => lhs; arg 1; rw [show n = q - lo + (lo + n - (q + 1) + 1) by omega]
  rw [List.take_add, List.drop_drop, show lo + (q - lo) = q by omega,
    List.drop_eq_getElem_cons hq, List.take_succ_cons]

private theorem mem_segment {x : Nat} (hx : x ∈ segment a lo n) :
    ∃ k, lo ≤ k ∧ k < lo + n ∧ a[k]? = some x := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  rw [segment, List.getElem?_take] at hi
  split at hi
  · rw [List.getElem?_drop, Array.getElem?_toList] at hi
    exact ⟨lo + i, by omega, by omega, hi⟩
  · contradiction

/-- Swap the chosen occurrence with the rightmost key before the ordinary scan. -/
def partition (a : Array Nat) (lo n : Nat) (hb : lo + n ≤ a.size) (i : Fin n) :
    LomutoResult :=
  have := i.isLt
  let b := a.swap (lo + i.val) (lo + n - 1) (by omega) (by omega)
  lomutoPartition b lo (lo + n - 1) (by omega) (by simp [b]; omega)

/-- The split around a particular occurrence, including its two exact costs. -/
structure Split (a : Array Nat) (lo n x : Nat) (p : LomutoResult) : Prop where
  perm : p.array.Perm a
  frame : Frame a p.array lo n
  lower : lo ≤ p.pivotIndex
  upper : p.pivotIndex < lo + n
  pivot : p.array[p.pivotIndex]? = some x
  left : AllLeUpper (segment p.array lo (p.pivotIndex - lo)) x
  right : AllGt x (segment p.array (p.pivotIndex + 1) (lo + n - (p.pivotIndex + 1)))
  comparisons : p.comparisons = n - 1
  swaps : p.swaps = p.pivotIndex - lo + 1

theorem partition_spec (hb : lo + n ≤ a.size) (i : Fin n) :
    Split a lo n (a[lo + i.val]'(by omega)) (partition a lo n hb i) := by
  have := i.isLt
  let b := a.swap (lo + i.val) (lo + n - 1) (by omega) (by omega)
  have hs : b.size = a.size := Array.size_swap
  have hr : lo + n - 1 < b.size := by omega
  have hx : b[lo + n - 1] = a[lo + i.val]'(by omega) := Array.getElem_swap_right
  let p := partition a lo n hb i
  change Split a lo n _ p
  have h : LomutoSpec b lo (lo + n - 1) hr p :=
    lomutoPartition_correct _ _ _ (by omega) hr
  have hl := h.lower
  have hu := h.upper
  have hp := h.perm.size_eq
  refine ⟨h.perm.trans (Array.swap_perm _ _), ?_, hl, by omega, ?_, ?_, ?_,
    h.comparisons.trans (by omega), h.swaps⟩
  · intro k hk
    rw [h.frame k (by omega)]
    unfold b
    rw [Array.getElem?_swap, if_neg (by omega : lo + n - 1 ≠ k),
      if_neg (by omega : lo + i.val ≠ k)]
  · rw [Array.getElem?_eq_getElem (by omega : p.pivotIndex < p.array.size), h.pivot, hx]
  · intro y hy
    obtain ⟨k, h₁, h₂, hk⟩ := mem_segment hy
    rw [Array.getElem?_eq_getElem (by omega : k < p.array.size)] at hk
    rw [← Option.some.inj hk, ← hx]
    exact h.left k h₁ (by omega)
  · intro y hy
    obtain ⟨k, h₁, h₂, hk⟩ := mem_segment hy
    rw [Array.getElem?_eq_getElem (by omega : k < p.array.size)] at hk
    rw [← Option.some.inj hk, ← hx]
    exact h.right k (by omega) (by omega)

variable {x : Nat} {p : LomutoResult}

theorem Split.decompose (h : Split a lo n x p) :
    (segment p.array lo (p.pivotIndex - lo) ++
      x :: segment p.array (p.pivotIndex + 1) (lo + n - (p.pivotIndex + 1))).Perm
      (segment a lo n) := by
  rw [← segment_split h.lower h.upper h.pivot]
  exact h.frame.segment_perm h.perm

/-! ## Recursive indexed execution -/

structure Result where
  array : Array Nat
  comparisons : Nat
  swaps : Nat
  deriving Repr, DecidableEq

/-- The extra swap selects the pivot before the partition scan. -/
def combine (p : LomutoResult) (l r : Result) : Result :=
  ⟨r.array, p.comparisons + l.comparisons + r.comparisons,
    1 + p.swaps + l.swaps + r.swaps⟩

/-- A decision tree for a subarray. For valid calls the length bounds recursion
depth. The executable wrapper supplies that bound automatically. -/
def program : Nat → Array Nat → Nat → Nat → Choices Result
  | 0, a, _, _ => .done ⟨a, 0, 0⟩
  | fuel + 1, a, lo, n =>
    if h : 2 ≤ n ∧ lo + n ≤ a.size then
      .pick n (by omega) fun i =>
        let p := partition a lo n h.2 i
        (program fuel p.array lo (p.pivotIndex - lo)).bind fun l =>
          (program fuel l.array (p.pivotIndex + 1) (lo + n - (p.pivotIndex + 1))).bind
            fun r => .done (combine p l r)
    else .done ⟨a, 0, 0⟩

/-- Run one schedule on a valid segment. -/
def sort (s : Schedule) (a : Array Nat) (lo n : Nat)
    (_hb : lo + n ≤ a.size := by get_elem_tactic) : Result :=
  (program n a lo n).run s 0

/-- Repeated keys are allowed. In particular, when all keys equal the pivot,
every schedule realizes the quadratic worst case. -/
structure Spec (a : Array Nat) (lo n : Nat) (o : Result) : Prop where
  perm : o.array.Perm a
  frame : Frame a o.array lo n
  ordered : Ordered (segment o.array lo n)
  comparisons : 2 * o.comparisons + n ≤ n * n
  swaps : o.swaps ≤ 3 * o.comparisons
  equalKeys : ∀ v, (∀ y ∈ segment a lo n, y = v) → 2 * o.comparisons + n = n * n

theorem Spec.segment_perm {o : Result} (h : Spec a lo n o) :
    (segment o.array lo n).Perm (segment a lo n) :=
  h.frame.segment_perm h.perm

private theorem trivial_spec (h : n ≤ 1) : Spec a lo n ⟨a, 0, 0⟩ := by
  have he : 2 * 0 + n = n * n := by interval_cases n <;> decide
  refine ⟨.rfl, fun _ _ => rfl, ?_, he.le, le_rfl, fun _ _ => he⟩
  change Ordered (segment a lo n)
  unfold segment
  interval_cases n
  · simp [Ordered]
  · cases a.toList.drop lo <;> simp [Ordered]

private theorem quadratic {a b l r : Nat}
    (hl : 2 * l + a ≤ a * a) (hr : 2 * r + b ≤ b * b) :
    2 * (a + b + l + r) + (a + b + 1) ≤ (a + b + 1) * (a + b + 1) := by
  nlinarith

private theorem worst {a l : Nat} (hl : 2 * l + a = a * a) :
    2 * (a + l + 0) + (a + 1) = (a + 1) * (a + 1) := by
  nlinarith

private theorem combine_spec {l r : Result} (hn : 2 ≤ n) (hb : lo + n ≤ a.size)
    (h : Split a lo n x p) (hl : Spec p.array lo (p.pivotIndex - lo) l)
    (hr : Spec l.array (p.pivotIndex + 1) (lo + n - (p.pivotIndex + 1)) r) :
    Spec a lo n (combine p l r) := by
  have h₁ := h.lower
  have h₂ := h.upper
  have hp := h.perm.size_eq
  have hc := h.comparisons
  have rightEq := hl.frame.disjoint (p := p.pivotIndex + 1)
    (m := lo + n - (p.pivotIndex + 1)) (.inr (by omega))
  have rightPerm := hr.segment_perm
  rw [rightEq] at rightPerm
  refine ⟨hr.perm.trans (hl.perm.trans h.perm), ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact (hr.frame k (by omega)).trans ((hl.frame k (by omega)).trans (h.frame k hk))
  · have pivotEq : r.array[p.pivotIndex]? = some x :=
      (hr.frame _ (by omega)).trans ((hl.frame _ (by omega)).trans h.pivot)
    change Ordered (segment r.array lo n)
    rw [segment_split h₁ h₂ pivotEq,
      hr.frame.disjoint (p := lo) (m := p.pivotIndex - lo) (.inl (by omega))]
    exact ordered_append_pivot hl.ordered hr.ordered
      (allLeUpper_of_perm hl.segment_perm h.left) (allGt_of_perm rightPerm h.right)
  · have hsum : n = (p.pivotIndex - lo) + (lo + n - (p.pivotIndex + 1)) + 1 := by omega
    have ci : p.comparisons = (p.pivotIndex - lo) + (lo + n - (p.pivotIndex + 1)) := by omega
    simp only [combine]
    rw [ci]
    convert quadratic hl.comparisons hr.comparisons using 1 <;> rw [← hsum]
  · have := h.swaps
    have := hl.swaps
    have := hr.swaps
    simp only [combine]
    omega
  · intro v hv
    have hval := fun y hy => hv y (h.decompose.mem_iff.mp hy)
    have hx : x = v := hval x (by simp)
    have hempty : lo + n - (p.pivotIndex + 1) = 0 := by
      let ys := segment p.array (p.pivotIndex + 1) (lo + n - (p.pivotIndex + 1))
      have hy : ys = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        have := h.right y hy
        have := hval y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
        omega
      have hlen := length_segment (a := p.array) (lo := p.pivotIndex + 1)
        (n := lo + n - (p.pivotIndex + 1)) (by omega)
      exact hlen.symm.trans (congrArg List.length hy)
    have cl := hl.equalKeys v fun y hy => hval y
      (List.mem_append_left _ hy)
    have cr := hr.comparisons
    rw [hempty] at cr
    have he : n = (p.pivotIndex - lo) + 1 := by omega
    simp only [combine]
    rw [show p.comparisons = p.pivotIndex - lo by omega, show r.comparisons = 0 by omega, he]
    exact worst cl

theorem program_correct (fuel : Nat) (hf : n ≤ fuel) (hb : lo + n ≤ a.size) :
    (program fuel a lo n).All (Spec a lo n) := by
  induction fuel generalizing a lo n with
  | zero => exact trivial_spec (by omega)
  | succ fuel ih =>
    rw [program]
    split
    · rename_i h
      rw [Choices.All]
      intro i
      let p := partition a lo n hb i
      have hs : Split a lo n _ p := partition_spec hb i
      have := hs.lower
      have := hs.upper
      have := hs.perm.size_eq
      apply (ih (a := p.array) (lo := lo) (n := p.pivotIndex - lo) (by omega) (by omega)).bind
      intro l hl
      have := hl.perm.size_eq
      apply (ih (a := l.array) (lo := p.pivotIndex + 1) (n := lo + n - (p.pivotIndex + 1))
        (by omega) (by omega)).bind
      exact fun _ hr => combine_spec h.1 hb hs hl hr
    · exact trivial_spec (by omega)

theorem sort_correct (s : Schedule) (hb : lo + n ≤ a.size) :
    Spec a lo n (sort s a lo n hb) :=
  (program_correct n le_rfl hb).run s 0

private theorem pairwise_of_ordered {xs : List Nat} (h : Ordered xs) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    exact List.pairwise_cons.mpr ⟨ordered_allLe_tail h, ih (ordered_tail h)⟩

/-- Erasing the counters and the external array agrees with functional quicksort
on the original slice, for every schedule and all multiplicities. -/
theorem sort_erase (s : Schedule) (hb : lo + n ≤ a.size) :
    segment (sort s a lo n hb).array lo n = quickSort (segment a lo n) := by
  have h := sort_correct s hb
  exact List.Perm.eq_of_pairwise' (pairwise_of_ordered h.ordered)
    (pairwise_of_ordered (quickSort_ordered _)) (h.segment_perm.trans (quickSort_perm _).symm)

/-- No pivot policy can avoid quadratic work on this family with two-way Lomuto. -/
theorem sort_equal_keys (s : Schedule) (v : Nat) (hb : lo + n ≤ a.size)
    (he : segment a lo n = List.replicate n v) :
    2 * (sort s a lo n hb).comparisons = n * (n - 1) := by
  have h := (sort_correct s hb).equalKeys v (by
    intro y hy
    rw [he] at hy
    exact (List.mem_replicate.mp hy).2)
  rw [Nat.mul_sub, Nat.mul_one]
  omega

end CLRS.Chapter07.Indexed
