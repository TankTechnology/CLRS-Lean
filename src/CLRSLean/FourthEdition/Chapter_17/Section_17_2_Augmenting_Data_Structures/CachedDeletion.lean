import CLRSLean.FourthEdition.Chapter_17.Section_17_2_Augmenting_Data_Structures.Execution

/-!
# Deletion with cached child fields

Deletion, joining and removal of the least key share two local repairs.
A node construction reads only the child caches. With a red sibling the
outer rotation follows the sibling's own repair. We charge the temporary
nodes fed to that rotation as well as the two nodes rebuilt by it.
-/

namespace CLRS.Chapter14.AugmentationExecution
open CLRS.Chapter13 (Color RBTree)
open AugmentedRBTree

variable {α β : Type} [Inhabited β] (aug : Augmentation α β)

/-- The left subtree has lost a black level. -/
def repairLeft (l : AugmentedRBTree α β) (k : α) (r : AugmentedRBTree α β) : Run α β :=
  match l with
  | .node .red a x _ b => make aug .red (make aug .black (pure a) x (pure b)) k (pure r)
  | _ =>
    match r with
    | .node .black c y _ d =>
      let t := make aug .red (pure c) y (pure d)
      after t (balanceRight aug l k t.tree)
    | .node .red (.node .black c y _ d) z _ e =>
      let inner := balanceRight aug d z (repaintRoot .red e)
      rotateLeft aug (make aug .black (pure l) k (make aug .red (pure c) y inner))
    | _ => make aug .red (pure l) k (pure r)

/-- Symmetric repair for a deficiency on the right. -/
def repairRight (l : AugmentedRBTree α β) (k : α) (r : AugmentedRBTree α β) : Run α β :=
  match r with
  | .node .red c y _ d => make aug .red (pure l) k (make aug .black (pure c) y (pure d))
  | _ =>
    match l with
    | .node .black a x _ b =>
      let t := make aug .red (pure a) x (pure b)
      after t (balanceLeft aug t.tree k r)
    | .node .red a x _ (.node .black c y _ d) =>
      let inner := balanceLeft aug (repaintRoot .red a) x c
      rotateRight aug (make aug .black (make aug .red inner y (pure d)) k (pure r))
    | _ => make aug .red (pure l) k (pure r)

theorem repairLeft_refines {l r : AugmentedRBTree α β} {k : α}
    (hl : WellAugmented aug l) (hr : WellAugmented aug r) :
    (repairLeft aug l k r).tree = baldL aug l k r := by
  unfold repairLeft baldL
  split
  · rename_i a x v b
    have hb : WellAugmented aug (make aug .black (pure a) x (pure b)).tree := by
      rw [make_refines aug _ _ _ _ hl.1 hl.2.1]
      exact wellAugmented_mk aug hl.1 hl.2.1
    rw [make_refines aug _ _ _ _ hb hr, make_refines aug _ _ _ _ hl.1 hl.2.1]
    rfl
  · split
    · rename_i c y v d
      change (balanceRight aug _ _ (make aug .red (pure c) y (pure d)).tree).tree = _
      rw [make_refines aug _ _ _ _ hr.1 hr.2.1]
      simp only [pure]
      rw [balanceRight_refines aug _ _ _ hl (wellAugmented_mk aug hr.1 hr.2.1)]
    · rename_i c y v d z w e
      let inner := balanceRight aug d z (repaintRoot .red e)
      change (make aug .red (make aug .black (pure l) k (pure c)) y inner).tree = _
      have hi : inner.tree = AugmentedRBTree.balanceRight aug d z (repaintRoot .red e) :=
        balanceRight_refines aug _ _ _ hr.1.2.1 (wellAugmented_repaintRoot aug _ hr.2.1)
      have hw : WellAugmented aug inner.tree := by
        rw [hi]
        exact wellAugmented_balanceRight aug hr.1.2.1 (wellAugmented_repaintRoot aug _ hr.2.1)
      have hb : WellAugmented aug (make aug .black (pure l) k (pure c)).tree := by
        rw [make_refines aug _ _ _ _ hl hr.1.1]
        exact wellAugmented_mk aug hl hr.1.1
      rw [make_refines aug _ _ _ _ hb hw, hi, make_refines aug _ _ _ _ hl hr.1.1]
      split <;> first | rfl | grind
    · rw [make_refines aug _ _ _ _ hl hr]
      split <;> first | grind | (split <;> first | rfl | grind)

theorem repairRight_refines {l r : AugmentedRBTree α β} {k : α}
    (hl : WellAugmented aug l) (hr : WellAugmented aug r) :
    (repairRight aug l k r).tree = baldR aug l k r := by
  unfold repairRight baldR
  split
  · rename_i c y v d
    have hb : WellAugmented aug (make aug .black (pure c) y (pure d)).tree := by
      rw [make_refines aug _ _ _ _ hr.1 hr.2.1]
      exact wellAugmented_mk aug hr.1 hr.2.1
    rw [make_refines aug _ _ _ _ hl hb, make_refines aug _ _ _ _ hr.1 hr.2.1]
    rfl
  · split
    · rename_i a x v b
      change (balanceLeft aug (make aug .red (pure a) x (pure b)).tree _ _).tree = _
      rw [make_refines aug _ _ _ _ hl.1 hl.2.1]
      simp only [pure]
      rw [balanceLeft_refines aug _ _ _ (wellAugmented_mk aug hl.1 hl.2.1) hr]
    · rename_i a x v c y w d
      let inner := balanceLeft aug (repaintRoot .red a) x c
      change (make aug .red inner y (make aug .black (pure d) k (pure r))).tree = _
      have hi : inner.tree = AugmentedRBTree.balanceLeft aug (repaintRoot .red a) x c :=
        balanceLeft_refines aug _ _ _ (wellAugmented_repaintRoot aug _ hl.1) hl.2.1.1
      have hw : WellAugmented aug inner.tree := by
        rw [hi]
        exact wellAugmented_balanceLeft aug (wellAugmented_repaintRoot aug _ hl.1) hl.2.1.1
      have hb : WellAugmented aug (make aug .black (pure d) k (pure r)).tree := by
        rw [make_refines aug _ _ _ _ hl.2.1.2.1 hr]
        exact wellAugmented_mk aug hl.2.1.2.1 hr
      rw [make_refines aug _ _ _ _ hw hb, hi, make_refines aug _ _ _ _ hl.2.1.2.1 hr]
      split <;> first | rfl | grind
    · rw [make_refines aug _ _ _ _ hl hr]
      split <;> first | grind | (split <;> first | rfl | grind)

theorem repairLeft_counts (l : AugmentedRBTree α β) (k : α) (r : AugmentedRBTree α β) :
    (repairLeft aug l k r).combineCalls ≤ 9 ∧ (repairLeft aug l k r).rotations ≤ 3 := by
  unfold repairLeft
  split
  · simp [make, pure]
  · split
    · rename_i c y v d
      have h := balanceRight_counts aug l (make aug .red (pure c) y (pure d)).tree k
      simp only [after, make, pure] at h ⊢
      omega
    · rename_i c y v d z w e
      have := balanceRight_counts aug d (repaintRoot .red e) z
      simp only [rotateLeft, make, pure]
      omega
    · simp [make, pure]

theorem repairRight_counts (l : AugmentedRBTree α β) (k : α) (r : AugmentedRBTree α β) :
    (repairRight aug l k r).combineCalls ≤ 9 ∧ (repairRight aug l k r).rotations ≤ 3 := by
  unfold repairRight
  split
  · simp [make, pure]
  · split
    · rename_i a x v b
      have h := balanceLeft_counts aug (make aug .red (pure a) x (pure b)).tree r k
      simp only [after, make, pure] at h ⊢
      omega
    · rename_i a x v c y w d
      have := balanceLeft_counts aug (repaintRoot .red a) c x
      simp only [rotateRight, make, pure]
      omega
    · simp [make, pure]

def rebuildLeft (black : Bool) (l : Run α β) (k : α) (r : AugmentedRBTree α β) : Run α β :=
  if black then after l (repairLeft aug l.tree k r) else make aug .red l k (pure r)

def rebuildRight (black : Bool) (l : AugmentedRBTree α β) (k : α) (r : Run α β) : Run α β :=
  if black then after r (repairRight aug l k r.tree) else make aug .red (pure l) k r

private theorem rebuildLeft_refines (b : Bool) (l : Run α β) (k : α) (r : AugmentedRBTree α β)
    (hl : WellAugmented aug l.tree) (hr : WellAugmented aug r) :
    (rebuildLeft aug b l k r).tree =
      if b then baldL aug l.tree k r else mk aug .red l.tree k r := by
  cases b
  · exact make_refines aug .red l (pure r) k hl hr
  · exact repairLeft_refines aug hl hr

private theorem rebuildRight_refines (b : Bool) (l : AugmentedRBTree α β) (k : α) (r : Run α β)
    (hl : WellAugmented aug l) (hr : WellAugmented aug r.tree) :
    (rebuildRight aug b l k r).tree =
      if b then baldR aug l k r.tree else mk aug .red l k r.tree := by
  cases b
  · exact make_refines aug .red (pure l) r k hl hr
  · exact repairRight_refines aug hl hr

private theorem rebuildLeft_counts (b : Bool) (l : Run α β) (k : α) (r : AugmentedRBTree α β) :
    (rebuildLeft aug b l k r).combineCalls ≤ l.combineCalls + 9 ∧
    (rebuildLeft aug b l k r).rotations ≤ l.rotations + 3 := by
  have := repairLeft_counts aug l.tree k r
  cases b <;> simp only [rebuildLeft, Bool.false_eq_true, ↓reduceIte, after, make, pure] <;> omega

private theorem rebuildRight_counts (b : Bool) (l : AugmentedRBTree α β) (k : α) (r : Run α β) :
    (rebuildRight aug b l k r).combineCalls ≤ r.combineCalls + 9 ∧
    (rebuildRight aug b l k r).rotations ≤ r.rotations + 3 := by
  have := repairRight_counts aug l k r.tree
  cases b <;> simp only [rebuildRight, Bool.false_eq_true, ↓reduceIte, after, make, pure] <;> omega

variable [Inhabited α]

def extractMin : AugmentedRBTree α β → α × Run α β
  | .empty => (default, pure .empty)
  | .node _ .empty k _ r => (k, pure r)
  | .node _ l k _ r =>
    let result := extractMin l
    (result.1, rebuildLeft aug (rootBlack l) result.2 k r)

def merge (l r : AugmentedRBTree α β) : Run α β :=
  match r with
  | .empty => pure l
  | _ =>
    match l with
    | .empty => pure r
    | _ =>
      let result := extractMin aug r
      rebuildRight aug (rootBlack r) l result.1 result.2

theorem extractMin_refines {t : AugmentedRBTree α β} (h : WellAugmented aug t) :
    (extractMin aug t).1 = (splitMin aug t).1 ∧
    (extractMin aug t).2.tree = (splitMin aug t).2 := by
  induction t with
  | empty => exact ⟨rfl, rfl⟩
  | node _ l k _ r ih =>
    cases l with
    | empty => exact ⟨rfl, rfl⟩
    | node c a x v b =>
      obtain ⟨hm, he⟩ := ih h.1
      have hw : WellAugmented aug (extractMin aug (.node c a x v b)).2.tree := by
        rw [he]
        exact wellAugmented_splitMin aug h.1
      rw [extractMin, splitMin] <;> try exact fun h => nomatch h
      simp only [rebuildLeft_refines aug _ _ _ _ hw h.2.1, hm, he]
      split <;> exact ⟨rfl, rfl⟩

theorem merge_refines {l r : AugmentedRBTree α β} (hl : WellAugmented aug l)
    (hr : WellAugmented aug r) : (merge aug l r).tree = join aug l r := by
  obtain ⟨hm, he⟩ := extractMin_refines aug hr
  have hw : WellAugmented aug (extractMin aug r).2.tree := by
    rw [he]
    exact wellAugmented_splitMin aug hr
  cases r with
  | empty => rfl
  | node =>
    cases l with
    | empty => rfl
    | node => simp only [merge, join, rebuildRight_refines aug _ _ _ _ hl hw, hm, he]

theorem extractMin_counts (t : AugmentedRBTree α β) :
    (extractMin aug t).2.combineCalls ≤ 9 * height t ∧
    (extractMin aug t).2.rotations ≤ 3 * height t := by
  induction t with
  | empty => simp [extractMin, pure]
  | node _ l k _ r ih =>
    cases l with
    | empty => simp [extractMin, pure]
    | node c a x v b =>
      have := rebuildLeft_counts aug (rootBlack (.node c a x v b))
        (extractMin aug (.node c a x v b)).2 k r
      rw [extractMin, height] <;> try exact fun h => nomatch h
      dsimp only
      omega

theorem merge_counts (l r : AugmentedRBTree α β) :
    (merge aug l r).combineCalls ≤ 9 * (height r + 1) ∧
    (merge aug l r).rotations ≤ 3 * (height r + 1) := by
  have hm := extractMin_counts aug r
  have hb := rebuildRight_counts aug (rootBlack r) l (extractMin aug r).1 (extractMin aug r).2
  unfold merge
  split
  · simp [pure]
  · split
    · simp [pure]
    · dsimp only
      omega

def descend (x : α) (lt : α → α → Bool) : AugmentedRBTree α β → Run α β
  | .empty => pure .empty
  | .node _ l k _ r =>
    if lt x k then rebuildLeft aug (rootBlack l) (descend x lt l) k r
    else if lt k x then rebuildRight aug (rootBlack r) l k (descend x lt r)
    else merge aug l r

def delete (x : α) (lt : α → α → Bool) (t : AugmentedRBTree α β) : Run α β :=
  mapTree repaintBlack (descend aug x lt t)

theorem descend_refines [DecidableEq α] (x : α) (lt : α → α → Bool)
    {t : AugmentedRBTree α β} (h : WellAugmented aug t) :
    (descend aug x lt t).tree = del aug x lt t := by
  induction t with
  | empty => rfl
  | node _ l k _ r il ir =>
    have el := il h.1
    have er := ir h.2.1
    have wl : WellAugmented aug (descend aug x lt l).tree := by
      rw [el]
      exact wellAugmented_del aug x lt h.1
    have wr : WellAugmented aug (descend aug x lt r).tree := by
      rw [er]
      exact wellAugmented_del aug x lt h.2.1
    rw [descend, del]
    split
    · rw [rebuildLeft_refines aug _ _ _ _ wl h.2.1, el]
    · split
      · rw [rebuildRight_refines aug _ _ _ _ h.1 wr, er]
      · exact merge_refines aug h.1 h.2.1

theorem delete_refines [DecidableEq α] (x : α) (lt : α → α → Bool)
    {t : AugmentedRBTree α β} (h : WellAugmented aug t) :
    (delete aug x lt t).tree = AugmentedRBTree.delete aug x lt t := by
  simp only [delete, mapTree, AugmentedRBTree.delete, descend_refines aug x lt h]

theorem delete_wellAugmented [DecidableEq α] (x : α) (lt : α → α → Bool)
    {t : AugmentedRBTree α β} (h : WellAugmented aug t) :
    WellAugmented aug (delete aug x lt t).tree := by
  rw [delete_refines aug x lt h]
  exact wellAugmented_delete aug x lt h

theorem delete_counts (x : α) (lt : α → α → Bool) (t : AugmentedRBTree α β) :
    (delete aug x lt t).combineCalls ≤ 9 * height t ∧
    (delete aug x lt t).rotations ≤ 3 * height t := by
  simp only [delete, mapTree]
  induction t with
  | empty => simp [descend, pure]
  | node _ l k _ r il ir =>
    rw [descend, height]
    split
    · have := rebuildLeft_counts aug (rootBlack l) (descend aug x lt l) k r
      omega
    · split
      · have := rebuildRight_counts aug (rootBlack r) l k (descend aug x lt r)
        omega
      · have := merge_counts aug l r
        omega

theorem delete_maintenanceCost_log_bound (aug : Augmentation Nat β) (x : Nat)
    (lt : Nat → Nat → Bool) (t : AugmentedRBTree Nat β) (hs : RBTree.RedBlackShape (toRB t))
    (combineCharge rotationCharge : Nat) :
    maintenanceCost combineCharge rotationCharge (delete aug x lt t) ≤
      combineCharge * (18 * Nat.log 2 (RBTree.size (toRB t) + 1)) +
      rotationCharge * (6 * Nat.log 2 (RBTree.size (toRB t) + 1)) := by
  have hc := delete_counts aug x lt t
  rw [height_eq_toRB] at hc
  have hh := RBTree.height_log_bound (toRB t) hs
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

end CLRS.Chapter14.AugmentationExecution
