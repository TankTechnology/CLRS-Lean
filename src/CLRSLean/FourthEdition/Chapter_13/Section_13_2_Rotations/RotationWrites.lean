import CLRSLean.FourthEdition.Chapter_13.Section_13_2_Rotations.Refinement

/-!
# Pointer assignments executed by a rotation

Each event sets one concrete left, right, parent or root field. The trace
chooses the old parent's side before replay and skips an absent middle child.
Replaying the assignments agrees with the simultaneous sparse update in
every represented context.
-/

namespace CLRS.Chapter13.RotationWrites
open RBStore (nil)

inductive Write where
  | root (value : Nat)
  | child (i : Nat) (left : Bool) (value : Nat)
  | parent (i value : Nat)
  deriving DecidableEq

def child (left : Bool) (v : Nat) (n : RBNode) :=
  if left then {n with left := v} else {n with right := v}

def modifyNode (s : RBStore) (i : Nat) (f : RBNode → RBNode) : RBStore :=
  {s with node := fun j => if j = i then (s.get j).map f else s.get j}

def applyWrite (s : RBStore) : Write → RBStore
  | .root v => {s with root := v}
  | .child i l v => modifyNode s i (child l v)
  | .parent i v => modifyNode s i (fun n => {n with parent := v})

def replay (s : RBStore) (writes : List Write) := writes.foldl applyWrite s

def link (s : RBStore) (p x y : Nat) : Write :=
  if p = nil then .root y else .child p ((s.get p).map RBNode.left == some x) y

def assignments (s : RBStore) (x y b p : Nat) (left : Bool) : List Write :=
  link s p x y :: (if b = nil then [] else [.parent b x]) ++
    [.child x (!left) b, .parent x y, .child y left x, .parent y p]

def left (s : RBStore) (x : Nat) : List Write :=
  match s.get x with
  | none => []
  | some nx =>
    match s.get nx.right with
    | none => []
    | some ny => assignments s x nx.right ny.left nx.parent true

def right (s : RBStore) (x : Nat) : List Write :=
  match s.get x with
  | none => []
  | some nx =>
    match s.get nx.left with
    | none => []
    | some ny => assignments s x nx.left ny.right nx.parent false

private def Linked (s : RBStore) (p x : Nat) :=
  ∃ n, s.get p = some n ∧ (n.left = x ∨ n.right = x)

private theorem contextual {s p x F q z G plug}
    (ctx : RotationContext s p x F q z G plug) :
    (p = q ∧ x = z) ∨ Linked s p x := by
  induction ctx with
  | hole => exact .inl ⟨rfl, rfl⟩
  | left inner _ hg _ _ _ _ _ _ _ _ ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | h
    · exact ⟨_, hg, .inl rfl⟩
    · exact h
  | right inner _ hg _ _ _ _ _ _ _ _ _ ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | h
    · exact ⟨_, hg, .inr rfl⟩
    · exact h

private theorem link_eq {s p x} (y : Nat) (h : p = nil ∨ Linked s p x) :
    applyWrite s (link s p x y) =
      if p = nil then {s with root := y} else modifyNode s p (reconnectNode x y) := by
  by_cases hp : p = nil
  · simp [hp, applyWrite, link]
  obtain ⟨n, hg, hx⟩ := h.resolve_left hp
  simp only [link, hp, ↓reduceIte, applyWrite, modifyNode, RBStore.mk.injEq, and_true]
  funext j
  by_cases hj : j = p
  · subst j
    by_cases hl : n.left = x
    · simp [hg, hl, child, reconnectNode]
    · simp [hg, hl, hx.resolve_left hl, child, reconnectNode]
  · simp [hj]

private theorem replay_eq {s : RBStore} {x y b p : Nat} {nx ny : RBNode} (l : Bool)
    (hx : s.get x = some nx) (hy : s.get y = some ny) (hlink : p = nil ∨ Linked s p x)
    (hxy : x ≠ y) (hpx : p ≠ x) (hpy : p ≠ y)
    (hb : b ≠ nil → b ≠ x ∧ b ≠ y ∧ b ≠ p) :
    replay s (assignments s x y b p l) =
      rotationPatch s x y b p
        {child (!l) b nx with parent := y} {child l x ny with parent := p} := by
  simp only [replay, assignments, List.cons_append, List.foldl_cons, link_eq y hlink]
  unfold RBStore.get at hx hy
  by_cases hp : p = nil <;> by_cases hbm : b = nil <;>
    simp only [hp, hbm, ↓reduceIte, List.nil_append, List.cons_append,
      List.foldl_cons, List.foldl_nil, applyWrite, modifyNode, RBStore.get,
      rotationPatch, RBStore.mk.injEq, and_true] <;> funext j
  all_goals
    by_cases jx : j = x
    · subst j
      simp only [hx, hxy, hpx.symm, ↓reduceIte, Option.map_some] <;>
      grind
    by_cases jy : j = y
    · subst j
      simp only [hy, hxy.symm, hpy.symm, ↓reduceIte, Option.map_some] <;>
      grind
    simp [jx, jy] <;> grind

/-- The middle subtree alone determines whether a sixth field is written. -/
def charge : RBTree → Nat
  | .empty => 5
  | .node .. => 6

private theorem length_eq {s j b B M} (h : StoreReprAt s j b B M) (x y p l) :
    (assignments s x y b p l).length = charge B := by
  cases h with
  | empty => simp [assignments, charge]
  | node hn => simp [assignments, hn, charge]

theorem left_correct {s p x F z G plug c A k d B m C}
    (h : StoreReprAt s p x (.node c A k (.node d B m C)) F)
    (ctx : RotationContext s p x F nil z G plug) :
    replay s (left s x) = (rotateLeftP s x).1 ∧ (left s x).length = charge B := by
  have hl := (contextual ctx).imp_left And.left
  cases h with
  | @node p x nx A right L R hx hg hp hA hR hxL hxR hLR hpF =>
    generalize hydef : nx.right = y at *
    cases hR with
    | @node _ _ ny B C M N hy hgy hpy hB hC hyM hyN hMN hxY =>
      have hxy : x ≠ y := by intro e; apply hxR; simp [e]
      have hpx : p ≠ x := by intro e; apply hpF; simp [e]
      have hpy' : p ≠ y := by intro e; apply hpF; simp [e]
      have hb : ny.left ≠ nil → ny.left ≠ x ∧ ny.left ≠ y ∧ ny.left ≠ p := by
        intro hn
        have hm := hB.root_mem hn
        simp only [Finset.mem_insert, Finset.mem_union] at hxR hpF
        grind
      simp only [left, rotateLeftP, hg, hydef, hgy, hp]
      exact ⟨replay_eq true hg hgy hl hxy hpx hpy' hb, length_eq hB _ _ _ _⟩

theorem right_correct {s p x F z G plug c A k d B m C}
    (h : StoreReprAt s p x (.node c (.node d A m B) k C) F)
    (ctx : RotationContext s p x F nil z G plug) :
    replay s (right s x) = (rotateRightP s x).1 ∧ (right s x).length = charge B := by
  have hl := (contextual ctx).imp_left And.left
  cases h with
  | @node p x nx left C R L hx hg hp hR hA hxR hxL hRL hpF =>
    generalize hydef : nx.left = y at *
    cases hR with
    | @node _ _ ny A B N M hy hgy hpy hC hB hyN hyM hNM hxY =>
      have hxy : x ≠ y := by intro e; apply hxR; simp [e]
      have hpx : p ≠ x := by intro e; apply hpF; simp [e]
      have hpy' : p ≠ y := by intro e; apply hpF; simp [e]
      have hb : ny.right ≠ nil → ny.right ≠ x ∧ ny.right ≠ y ∧ ny.right ≠ p := by
        intro hn
        have hm := hB.root_mem hn
        simp only [Finset.mem_insert, Finset.mem_union] at hxR hpF
        grind
      simp only [right, rotateRightP, hg, hydef, hgy, hp]
      exact ⟨replay_eq false hg hgy hl hxy hpx hpy' hb, length_eq hB _ _ _ _⟩

theorem missing {s : RBStore} {x : Nat} (h : s.get x = none) :
    left s x = [] ∧ right s x = [] := by simp [left, right, h]

theorem left_missing {s : RBStore} {x : Nat} {n : RBNode}
    (h : s.get x = some n) (hp : s.get n.right = none) :
    left s x = [] := by simp [left, h, hp]

theorem right_missing {s : RBStore} {x : Nat} {n : RBNode}
    (h : s.get x = some n) (hp : s.get n.left = none) :
    right s x = [] := by simp [right, h, hp]

end CLRS.Chapter13.RotationWrites
