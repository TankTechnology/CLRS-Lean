import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange
import Mathlib.Order.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Indexed minimum queue

A tournament tree has a permanent slot for each vertex. Slots follow low
bits first. A missing subtree needs no storage and a missing leaf denotes an
inactive vertex. Internal nodes store a winning vertex and key. Replacing a
leaf rebuilds one path and reads the cached winner of each sibling. The
counter charges one update frame per level, including the leaf. Each visit makes
at most one key comparison. The root winner is available in constant time.
-/

namespace CLRS.IndexedQueue

variable {n : ℕ} {K : Type} [LinearOrder K]

inductive Heap (n : ℕ) (K : Type) where
  | empty
  | node (winner : Option (Fin n × K)) (l r : Heap n K)

namespace Heap

def best : Heap n K → Option (Fin n × K)
  | .empty => none
  | .node w _ _ => w

private def left : Heap n K → Heap n K
  | .empty => .empty
  | .node _ l _ => l

private def right : Heap n K → Heap n K
  | .empty => .empty
  | .node _ _ r => r

private def pick : Option (Fin n × K) → Option (Fin n × K) → Option (Fin n × K)
  | none, b => b
  | a, none => a
  | some a, some b => if a.2 ≤ b.2 then some a else some b

private def link (l r : Heap n K) : Heap n K := .node (pick l.best r.best) l r

private def read (t : Heap n K) : ℕ → ℕ → Option (Fin n × K)
  | 0, _ => t.best
  | d+1, i => if i % 2 = 0 then read t.left d (i/2) else read t.right d (i/2)

private def Valid (t : Heap n K) : ℕ → Prop
  | 0 => True
  | d+1 => t.best = pick t.left.best t.right.best ∧ Valid t.left d ∧ Valid t.right d

private def put (t : Heap n K) (x : Option (Fin n × K)) : ℕ → ℕ → Heap n K × ℕ
  | 0, _ => (.node x .empty .empty, 1)
  | d+1, i =>
    if i % 2 = 0 then
      let a := put t.left x d (i/2)
      (link a.1 t.right, a.2 + 1)
    else
      let a := put t.right x d (i/2)
      (link t.left a.1, a.2 + 1)

private theorem put_work (t : Heap n K) (x : Option (Fin n × K)) (d i : ℕ) :
    (t.put x d i).2 = d + 1 := by
  induction d generalizing t i with
  | zero => rfl
  | succ d ih => rw [put]; split <;> simp [ih]

private theorem valid_put (t : Heap n K) (x : Option (Fin n × K)) (d i : ℕ)
    (h : t.Valid d) : (t.put x d i).1.Valid d := by
  induction d generalizing t i with
  | zero => trivial
  | succ d ih =>
    rw [Valid] at h
    rw [put]
    split <;> simp only [Valid, link, left, right, best, true_and]
    · exact ⟨ih _ _ h.2.1, h.2.2⟩
    · exact ⟨h.2.1, ih _ _ h.2.2⟩

private theorem read_put (t : Heap n K) (x : Option (Fin n × K)) (d i j : ℕ)
    (hi : i < 2^d) (hj : j < 2^d) :
    (t.put x d i).1.read d j = if j = i then x else t.read d j := by
  induction d generalizing t i j with
  | zero =>
    simp only [Nat.pow_zero] at hi hj
    rw [if_pos (show j = i by omega)]
    rfl
  | succ d ih =>
    rw [Nat.pow_succ] at hi hj
    rw [put, read, read]
    split_ifs <;> simp only [link, left, right] <;> try omega
    all_goals
      first | rfl | (rw [ih _ _ _ (by omega) (by omega)]; split <;> first | rfl | omega)

private theorem origin (t : Heap n K) (d : ℕ) (h : t.Valid d) {z : Fin n × K}
    (hw : t.best = some z) : ∃ j < 2^d, t.read d j = some z := by
  induction d generalizing t with
  | zero => exact ⟨0, Nat.one_pos, hw⟩
  | succ d ih =>
    rw [Valid] at h
    rw [h.1] at hw
    have hor : t.left.best = some z ∨ t.right.best = some z := by
      cases hl : t.left.best <;> cases hr : t.right.best <;> simp [hl, hr, pick] at hw ⊢
      all_goals first | exact hw | (split at hw <;> simp at hw <;> simp [hw])
    rw [Nat.pow_succ]
    rcases hor with hl | hr
    · obtain ⟨j,hj,hv⟩ := ih _ h.2.1 hl
      refine ⟨2*j, by omega, ?_⟩
      rw [read, if_pos (by omega), show 2*j/2 = j by omega, hv]
    · obtain ⟨j,hj,hv⟩ := ih _ h.2.2 hr
      refine ⟨2*j+1, by omega, ?_⟩
      rw [read, if_neg (by omega), show (2*j+1)/2 = j by omega, hv]

private theorem beats (t : Heap n K) (d j : ℕ) (h : t.Valid d) (hj : j < 2^d)
    {z : Fin n × K} (hr : t.read d j = some z) :
    ∃ w, t.best = some w ∧ w.2 ≤ z.2 := by
  induction d generalizing t j with
  | zero => exact ⟨z,hr,le_rfl⟩
  | succ d ih =>
    rw [Nat.pow_succ] at hj
    rw [Valid] at h
    rw [read] at hr
    rw [h.1]
    split at hr
    · obtain ⟨w,hw,hle⟩ := ih _ _ h.2.1 (by omega) hr
      rw [hw]
      cases t.right.best with
      | none => exact ⟨_, rfl, hle⟩
      | some b =>
        rw [pick]
        split
        · exact ⟨_, rfl, hle⟩
        · exact ⟨_, rfl, le_trans (le_of_not_ge ‹_›) hle⟩
    · obtain ⟨w,hw,hle⟩ := ih _ _ h.2.2 (by omega) hr
      rw [hw]
      cases t.left.best with
      | none => exact ⟨_, rfl, hle⟩
      | some a =>
        rw [pick]
        split
        · exact ⟨_, rfl, le_trans ‹_› hle⟩
        · exact ⟨_, rfl, hle⟩

/-- The slot map specifies both live leaves and padding. -/
def Represents (t : Heap n K) (f : Fin n → Option K) : Prop :=
  t.Valid (Nat.clog 2 n) ∧ ∀ j < 2 ^ Nat.clog 2 n,
    t.read (Nat.clog 2 n) j =
      if hj : j < n then (f ⟨j,hj⟩).map (fun k => (⟨j,hj⟩, k)) else none

private theorem fits (i : Fin n) : i.val < 2 ^ Nat.clog 2 n :=
  lt_of_lt_of_le i.isLt ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)

/-- Activate, change or deactivate a slot. -/
def change (t : Heap n K) (i : Fin n) (k : Option K) : Heap n K × ℕ :=
  t.put (k.map (fun a => (i,a))) (Nat.clog 2 n) i.val

@[simp] theorem change_work (t : Heap n K) (i : Fin n) (k : Option K) :
    (t.change i k).2 = Nat.clog 2 n + 1 := put_work _ _ _ _

variable {t : Heap n K} {f : Fin n → Option K}

theorem Represents.change (h : t.Represents f) (i : Fin n) (k : Option K) :
    (t.change i k).1.Represents (fun j => if j = i then k else f j) := by
  refine ⟨valid_put _ _ _ _ h.1, fun j hj => ?_⟩
  unfold Heap.change
  rw [read_put _ _ _ _ _ (fits i) hj, h.2 j hj]
  by_cases he : j = i.val
  · subst j
    simp [i.isLt]
  · rw [if_neg he]
    by_cases hjn : j < n
    · have hn : (⟨j,hjn⟩ : Fin n) ≠ i := fun he' => he (congrArg Fin.val he')
      simp [hjn, hn]
    · simp [hjn]

private theorem Represents.read_live (h : t.Represents f) (v : Fin n) (k : K)
    (hk : f v = some k) : t.read (Nat.clog 2 n) v.val = some (v,k) := by
  rw [h.2 _ (fits v)]
  simp [v.isLt, hk]

/-- All and only live vertices compete. The tie rule need not be exposed. -/
theorem Represents.minimum (h : t.Represents f) {i : Fin n} {k : K}
    (hw : t.best = some (i,k)) :
    f i = some k ∧ ∀ v b, f v = some b → k ≤ b := by
  constructor
  · obtain ⟨j, hj, hr⟩ := origin _ _ h.1 hw
    rw [h.2 _ hj] at hr
    split at hr
    · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hr
      cases he
      exact ha
    · contradiction
  · intro v b hv
    obtain ⟨w, he, hle⟩ := beats _ _ _ h.1 (fits v) (h.read_live v b hv)
    rw [hw] at he
    cases he
    exact hle

theorem Represents.no_live (h : t.Represents f) (hw : t.best = none) (v : Fin n) :
    f v = none := by
  cases hv : f v with
  | none => rfl
  | some b =>
    obtain ⟨_, he, _⟩ := beats _ _ _ h.1 (fits v) (h.read_live v b hv)
    simp [hw] at he

/-- Refresh just the touched slots. Repeated identifiers are permitted. -/
def sync (t : Heap n K) (g : Fin n → Option K) : List (Fin n) → Heap n K × ℕ
  | [] => (t, 0)
  | i :: rest =>
    let p := t.change i (g i)
    let r := sync p.1 g rest
    (r.1, p.2 + r.2)

@[simp] theorem sync_work (t : Heap n K) (g : Fin n → Option K) (xs : List (Fin n)) :
    (t.sync g xs).2 = xs.length * (Nat.clog 2 n + 1) := by
  induction xs generalizing t with
  | nil => simp [sync]
  | cons i xs ih => simp [sync, ih, Nat.succ_mul, Nat.add_comm]

theorem Represents.sync (h : t.Represents f) (g : Fin n → Option K) (xs : List (Fin n))
    (hoff : ∀ j, j ∉ xs → f j = g j) : (t.sync g xs).1.Represents g := by
  induction xs generalizing t f with
  | nil =>
    have he : f = g := funext fun j => hoff j (by simp)
    exact he ▸ h
  | cons i xs ih =>
    apply ih (h.change i (g i))
    intro j hj
    split
    · subst j; rfl
    · exact hoff j (by simp [*])

private theorem empty_rep : (empty : Heap n K).Represents (fun _ => none) := by
  have hv (d : ℕ) : (empty : Heap n K).Valid d := by
    induction d with
    | zero => trivial
    | succ d ih => exact ⟨rfl, ih, ih⟩
  have hr (d j : ℕ) : (empty : Heap n K).read d j = none := by
    induction d generalizing j with
    | zero => rfl
    | succ d ih => simp [read, left, right, ih]
  exact ⟨hv _, fun j _ => by simp [hr]⟩

/-- Initialize by writing each slot once. -/
def build (g : Fin n → Option K) : Heap n K × ℕ := empty.sync g (List.finRange n)

theorem build_rep (g : Fin n → Option K) : (build g).1.Represents g :=
  empty_rep.sync g _ (by simp)

@[simp] theorem build_work (g : Fin n → Option K) :
    (build g).2 = n * (Nat.clog 2 n + 1) := by simp [build]

end Heap
end CLRS.IndexedQueue
