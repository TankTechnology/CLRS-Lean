import CLRSLean.FourthEdition.Chapter_12.Section_12_3_Insertion_And_Deletion

/-!
# Deletion in a parent-linked binary search tree

The root handle travels with the store. A recursive descent reads pointers
directly. Removing a node with a right subtree detaches its successor,
repairs the successor's former child link and transplants the successor at
the old position. Detached cells need no deallocation. Every record outside
the input footprint is unchanged. A bound from the allocated store size
suffices even when inputs contain unrelated records.
-/

namespace CLRS.Chapter12.BSTree.ParentDeletion

/-- The first pointer is the required parent and the second is the subtree root. -/
inductive Repr (s : Store) : Option Nat → Option Nat → BSTree → Finset Nat → Prop where
  | nil (p) : Repr s p none .empty ∅
  | node {p i k lp rp l r L R}
      (read : s.get i = some ⟨k, lp, rp, p⟩)
      (left : Repr s (some i) lp l L) (right : Repr s (some i) rp r R)
      (outL : i ∉ L) (outR : i ∉ R) (sep : Disjoint L R) :
      Repr s p (some i) (.node l k r) (Insert.insert i (L ∪ R))

structure Handle where
  store : Store
  root : Option Nat

def Represents (h : Handle) (t : BSTree) (S : Finset Nat) := Repr h.store none h.root t S

def Frame (s s' : Store) (F : Finset Nat) := ∀ j ∉ F, s'.get j = s.get j

variable {s s' : Store} {p q : Option Nat} {t : BSTree} {F : Finset Nat}

theorem Repr.forget (h : Repr s p q t F) : RepresentsW s q t F := by
  induction h with
  | nil => exact .nil
  | node hg _ _ hl hr hd il ir => exact .node hg il ir hl hr hd

theorem Repr.agree (h : Repr s p q t F) (e : ∀ j ∈ F, s'.get j = s.get j) :
    Repr s' p q t F := by
  induction h with
  | nil => exact .nil _
  | node hg _ _ hl hr hd il ir =>
    exact .node ((e _ (by simp)).trans hg)
      (il fun j hj => e j (by simp [hj])) (ir fun j hj => e j (by simp [hj])) hl hr hd

theorem Repr.frame {G} (h : Repr s p q t F) (fr : Frame s s' G) (hd : Disjoint F G) :
    Repr s' p q t F :=
  h.agree fun j hj => fr j (Finset.disjoint_left.mp hd hj)

theorem Repr.allocate (h : Repr s p q t F) (j : Nat) (hj : j ∈ F) : j ∈ s.map.keys := by
  induction h with
  | nil => simp at hj
  | node hg _ _ _ _ _ il ir =>
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?]
      unfold Store.get at hg
      simp [hg]
    · exact (Finset.mem_union.mp h).elim il ir

theorem Repr.card_le (h : Repr s p q t F) : F.card ≤ s.map.size := by
  have hs : F ⊆ s.map.keys.toFinset := fun j hj => List.mem_toFinset.mpr (h.allocate j hj)
  exact (Finset.card_le_card hs).trans
    ((List.toFinset_card_le _).trans_eq Std.HashMap.length_keys)

private theorem child_lt {i : Nat} {L R : Finset Nat} (h : i ∉ L) :
    L.card < (Insert.insert i (L ∪ R)).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset
    (show L ⊆ Insert.insert i (L ∪ R) from fun j hj => by simp [hj])).mpr ⟨i, by simp, h⟩)

private theorem Repr.set_away {i : Nat} (h : Repr s p q t F) (hi : i ∉ F) (n : Node) :
    Repr (s.set i n) p q t F :=
  h.agree fun j hj => Store.get_set_ne (by intro e; subst j; exact hi hj)

/-- Set just the root's parent when the subtree is nonempty. -/
def reparent (s : Store) (root parent : Option Nat) : Store :=
  match root with
  | none => s
  | some i =>
    match s.get i with
    | none => s
    | some n => s.set i {n with parent := parent}

theorem Repr.reparent_to (h : Repr s p q t F) (new : Option Nat) :
    Repr (reparent s q new) new q t F ∧ Frame s (reparent s q new) F := by
  cases h with
  | nil => exact ⟨.nil _, fun _ _ => rfl⟩
  | @node p i k lp rp l r L R hg hl hr hil hir hd =>
    simp only [reparent, hg]
    exact ⟨.node (Store.get_set_self ..) (hl.set_away hil _) (hr.set_away hir _) hil hir hd,
      fun j hj => Store.get_set_ne (by intro e; subst j; simp at hj)⟩

def link (i : Nat) (n : Node) (h : Handle) : Handle := ⟨h.store.set i n, some i⟩

variable {i k : Nat} {lp rp : Option Nat} {l r : BSTree} {L R : Finset Nat}

private theorem reconnect {h : Handle} {L' R' : Finset Nat}
    (hl : Repr h.store (some i) lp l L') (hr : Repr h.store (some i) rp r R')
    (sl : L' ⊆ L) (sr : R' ⊆ R) (hil : i ∉ L) (hir : i ∉ R) (hd : Disjoint L R)
    (fr : Frame s h.store (Insert.insert i (L ∪ R))) (k : Nat) (p : Option Nat) :
    let a := link i ⟨k, lp, rp, p⟩ h
    Repr a.store p a.root (.node l k r) (Insert.insert i (L' ∪ R')) ∧
    Frame s a.store (Insert.insert i (L ∪ R)) := by
  have il := mt (@sl i) hil
  have ir := mt (@sr i) hir
  exact ⟨.node (Store.get_set_self ..) (hl.set_away il _) (hr.set_away ir _) il ir
    (hd.mono sl sr), fun j hj =>
      (Store.get_set_ne (by intro e; subst j; simp at hj)).trans (fr j hj)⟩

structure Extraction where
  rest : Handle
  index : Nat
  key : Nat

def extract : Nat → Store → Option Nat → Extraction
  | 0, s, q => ⟨⟨s,q⟩, 0, 0⟩
  | _+1, s, none => ⟨⟨s,none⟩, 0, 0⟩
  | fuel+1, s, some i =>
    match s.get i with
    | none => ⟨⟨s,none⟩, 0, 0⟩
    | some n =>
      match n.left with
      | none => ⟨⟨reparent s n.right n.parent, n.right⟩, i, n.key⟩
      | some j =>
        let a := extract fuel s (some j)
        {a with rest := link i {n with left := a.rest.root} a.rest}

theorem extract_correct (h : Repr s p q t F) (hne : t ≠ .empty) (fuel : Nat) (hf : F.card ≤ fuel) :
    let a := extract fuel s q
    a.index ∈ F ∧ a.key = minKey t ∧ Frame s a.rest.store F ∧
    ∃ G ⊆ F, a.index ∉ G ∧ Repr a.rest.store p a.rest.root (deleteMin t) G := by
  induction h generalizing fuel with
  | nil => contradiction
  | @node p i k lp rp l r L R hg hl hr hil hir hd il ir =>
    have sz := child_lt (R := R) hil
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [extract, hg]
      cases hl with
      | nil =>
        simp only [deleteMin, minKey]
        obtain ⟨hw, fr⟩ := hr.reparent_to p
        exact ⟨by simp, trivial, fun j hj => fr j (by simp at hj; tauto),
          R, fun j hj => by simp [hj], hir, hw⟩
      | @node _ j y a b A B M N hread _ _ _ _ _ =>
        simp only [deleteMin, minKey]
        obtain ⟨hm, he, fr, G, hs, hnot, hw⟩ := il (by simp) fuel (by omega)
        have hrr := hr.frame fr hd.symm
        obtain ⟨hw', fr'⟩ := reconnect (h := (extract fuel s (some j)).rest)
          hw hrr hs (Finset.Subset.refl _) hil hir hd
          (fun z hz => fr z (by intro hz'; exact hz (Finset.mem_insert_of_mem (Finset.mem_union_left _ hz')))) k p
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hm), he, fr', Insert.insert i (G ∪ R), ?_, ?_, hw'⟩
        · exact Finset.insert_subset_insert i (Finset.union_subset_union hs (Finset.Subset.refl _))
        · intro ha
          rcases Finset.mem_insert.mp ha with e | h
          · apply hil; rw [← e]; exact hm
          · exact (Finset.mem_union.mp h).elim hnot (Finset.disjoint_left.mp hd hm)

/-- Changes one root and its former child links. The choice of successor
also when the left side is empty agrees with the book model's deleteRoot. -/
def replace (fuel : Nat) (s : Store) (n : Node) : Handle :=
  match n.right with
  | none => ⟨reparent s n.left n.parent, n.left⟩
  | some j =>
    let a := extract fuel s (some j)
    let parent := some a.index
    let s' := reparent a.rest.store n.left parent
    let s'' := reparent s' a.rest.root parent
    ⟨s''.set a.index ⟨a.key, n.left, a.rest.root, n.parent⟩, parent⟩

def Correct (s : Store) (p : Option Nat) (F : Finset Nat) (h : Handle) (t : BSTree) :=
  Frame s h.store F ∧ ∃ G ⊆ F, Repr h.store p h.root t G

private theorem replace_correct (hl : Repr s (some i) lp l L) (hr : Repr s (some i) rp r R)
    (hd : Disjoint L R) (fuel : Nat) (hf : R.card ≤ fuel) (p : Option Nat) (k : Nat) :
    Correct s p (Insert.insert i (L ∪ R)) (replace fuel s ⟨k,lp,rp,p⟩)
      (deleteRoot (.node l k r)) := by
  cases hr with
  | nil =>
    obtain ⟨hw, fr⟩ := hl.reparent_to p
    simp only [replace, deleteRoot]
    exact ⟨fun j hj => fr j (by intro h; apply hj; simp [h]), L, fun j hj => by simp [hj], hw⟩
  | @node _ j y a b A B M N hg hA hB hm hn hd' =>
    let R := Insert.insert j (M ∪ N)
    let out := extract fuel s (some j)
    have hright : Repr s (some i) (some j) (.node A y B) R :=
      .node hg hA hB hm hn hd'
    obtain ⟨hidx, he, fr, G, hs, hnot, hw⟩ := extract_correct hright (by simp) fuel hf
    obtain ⟨hwL, frL⟩ := (hl.frame fr hd).reparent_to (some out.index)
    have hLG : Disjoint L G := hd.mono_right hs
    obtain ⟨hwR, frR⟩ := (hw.frame frL hLG.symm).reparent_to (some out.index)
    have hin : out.index ∉ L := Finset.disjoint_right.mp hd hidx
    have hout : out.index ∈ R := hidx
    have hout' : out.index ∉ G := hnot
    simp only [deleteRoot, replace]
    refine ⟨?_, Insert.insert out.index (L ∪ G), ?_, ?_⟩
    · intro z hz
      have hzl : z ∉ L := fun h => hz (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hzr : z ∉ R := fun h => hz (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have hzg : z ∉ G := fun h => hzr (hs h)
      have hne : out.index ≠ z := by intro e; subst z; exact hzr hout
      exact (Store.get_set_ne hne).trans
        ((frR z hzg).trans ((frL z hzl).trans (fr z hzr)))
    · intro z hz
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_union_right _ hout
      · exact Finset.union_subset_union (Finset.Subset.refl _) hs hz
    · rw [← he]
      exact .node (Store.get_set_self ..) ((hwL.frame frR hLG).set_away hin _)
        (hwR.set_away hout' _) hin hout' hLG

def descend (x : Nat) : Nat → Store → Option Nat → Handle
  | 0, s, q => ⟨s,q⟩
  | _+1, s, none => ⟨s,none⟩
  | fuel+1, s, some i =>
    match s.get i with
    | none => ⟨s,none⟩
    | some n =>
      if x < n.key then
        let h := descend x fuel s n.left
        link i {n with left := h.root} h
      else if n.key < x then
        let h := descend x fuel s n.right
        link i {n with right := h.root} h
      else replace fuel s n

theorem descend_correct (h : Repr s p q t F) (x fuel : Nat) (hf : F.card ≤ fuel) :
    Correct s p F (descend x fuel s q) (delete x t) := by
  induction h generalizing fuel with
  | nil =>
    cases fuel <;> exact ⟨fun _ _ => rfl, ∅, Finset.Subset.refl _, .nil _⟩
  | @node p i k lp rp l r L R hg hl hr hil hir hd il ir =>
    have sz := child_lt (R := R) hil
    have sz' := child_lt (R := L) hir
    rw [Finset.union_comm R L] at sz'
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [descend, hg, delete]
      split
      · obtain ⟨fr, G, hs, hw⟩ := il fuel (by omega)
        obtain ⟨hw', fr'⟩ := reconnect (h := descend x fuel s lp) hw (hr.frame fr hd.symm)
          hs (Finset.Subset.refl _) hil hir hd
          (fun z hz => fr z (fun h => hz (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))) k p
        exact ⟨fr', _, Finset.insert_subset_insert i (Finset.union_subset_union hs
          (Finset.Subset.refl _)), hw'⟩
      · split
        · obtain ⟨fr, G, hs, hw⟩ := ir fuel (by omega)
          obtain ⟨hw', fr'⟩ := reconnect (h := descend x fuel s rp) (hl.frame fr hd) hw
            (Finset.Subset.refl _) hs hil hir hd
            (fun z hz => fr z (fun h => hz (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))) k p
          exact ⟨fr', _, Finset.insert_subset_insert i (Finset.union_subset_union
            (Finset.Subset.refl _) hs), hw'⟩
        · exact replace_correct hl hr hd fuel (by omega) p k

def execute (x : Nat) (h : Handle) : Handle := descend x h.store.map.size h.store h.root

/-- The output is ordered, all reachable child links point back to their
parents, the root is parentless, and all writes stay within the input tree. -/
theorem execute_correct {h : Handle} (hr : Represents h t F) (ht : Ordered t) (x : Nat) :
    Ordered (delete x t) ∧ Frame h.store (execute x h).store F ∧
    ∃ G ⊆ F, Represents (execute x h) (delete x t) G :=
  ⟨delete_ordered ht, descend_correct hr x _ (Repr.card_le hr)⟩

private theorem link_same {h : Handle} {i k lp rp p}
    (hg : s.get i = some ⟨k,lp,rp,p⟩) (he : ∀ j, h.store.get j = s.get j) :
    ∀ j, (link i ⟨k,lp,rp,p⟩ h).store.get j = s.get j := by
  intro j
  by_cases hj : i = j
  · subst j
    exact (Store.get_set_self ..).trans hg.symm
  · exact (Store.get_set_ne hj).trans (he _)

private theorem descend_absent (h : Repr s p q t F) (x fuel : Nat) (hx : ¬InTree x t) :
    (descend x fuel s q).root = q ∧ ∀ j, (descend x fuel s q).store.get j = s.get j := by
  induction h generalizing fuel with
  | nil =>
    cases fuel <;> exact ⟨rfl, fun _ => rfl⟩
  | @node p i k lp rp l r L R hg hl hr hil hir hd il ir =>
    cases fuel with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ fuel =>
      rw [InTree] at hx
      simp only [descend, hg]
      split
      · obtain ⟨hr, he⟩ := il fuel (fun h => hx (.inr (.inl h)))
        rw [hr]
        exact ⟨rfl, link_same hg he⟩
      · split
        · obtain ⟨hr, he⟩ := ir fuel (fun h => hx (.inr (.inr h)))
          rw [hr]
          exact ⟨rfl, link_same hg he⟩
        · exact False.elim (hx (.inl (by omega)))

/-- Searching for an absent key preserves every record, even on the search path. -/
theorem execute_absent {h : Handle} (hr : Represents h t F) {x : Nat} (hx : ¬InTree x t) :
    (execute x h).root = h.root ∧ ∀ j, (execute x h).store.get j = h.store.get j :=
  descend_absent hr x _ hx

end CLRS.Chapter12.BSTree.ParentDeletion
