import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.RunningTime
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.WellFormed

/-!
# B-tree page reads and writes

Each operation returns its updated tree and the counters for that execution.
A node occupies one page. Every recursive entry reads it, even when the
caller just examined it. Each inspected child or sibling costs another read.
The predecessor and successor walks count every page visited, once per walk.
No cache reuse is assumed between walks.

A leaf or ordinary rebuilt parent costs one write. A split or borrow writes
the parent and two children. A merge writes the parent and combined child.
Root normalization reads the root and writes the root pointer if it contracts.
Page allocation, reclamation, separator comparisons and the representation
costs of Lean lists are outside this abstract I/O model.

The deletion theorem separates the general multiset case from unique keys.
With unique keys, a predecessor or successor is extreme in the selected
subtree. It remains extreme after repairs and cannot be an internal separator
there. Thus there is at most one replacement walk. With duplicate keys this
argument need not apply, so we also give a bound allowing repeated walks.
-/

namespace CLRS.Chapter18.BTree.PageIO

structure Counts where
  reads : Nat
  writes : Nat
  helperReads : Nat := 0
  deriving DecidableEq, Repr

def Counts.total (c : Counts) : Nat := c.reads + c.writes + c.helperReads

structure Result where
  tree : BTree
  counts : Counts
  deriving Repr

def frame (localCost : Counts) (rebuild : BTree → BTree) (r : Result) : Result :=
  ⟨rebuild r.tree, ⟨localCost.reads + r.counts.reads,
    localCost.writes + r.counts.writes, localCost.helperReads + r.counts.helperReads⟩⟩

def splitCost : Counts := ⟨2, 3, 0⟩
def descendCost : Counts := ⟨2, 1, 0⟩
def borrowCost (siblings : Nat) : Counts := ⟨2 + siblings, 3, 0⟩
def mergeCost (siblings : Nat) : Counts := ⟨2 + siblings, 2, 0⟩

/-- Execute insertion while recording full-child splits and ordinary descents. -/
def insert (t x : Nat) : BTree → Result
  | node ks cs =>
    if cs.isEmpty then ⟨node (sortedInsert x ks) [], ⟨1,1,0⟩⟩
    else
      let i := findChild ks x
      match _hc : cs[i]? with
      | none => ⟨node ks cs, ⟨1,0,0⟩⟩
      | some c =>
        match _hcc : c with
        | node cKeys cChildren =>
          if cKeys.length = 2 * t - 1 then
            let median := cKeys.getD (t - 1) 0
            let left := node (cKeys.take (t - 1)) (cChildren.take t)
            let right := node (cKeys.drop t) (cChildren.drop t)
            let rebuild := fun l r => node (ks.take i ++ median :: ks.drop i)
              (cs.take i ++ [l, r] ++ cs.drop (i + 1))
            if x < median then
              frame splitCost (fun l => rebuild l right) (insert t x left)
            else
              frame splitCost (fun r => rebuild left r) (insert t x right)
          else
            frame descendCost (fun r => node ks (cs.set i r)) (insert t x c)
termination_by tr => heightOf tr
decreasing_by
  all_goals
    have hmem : node cKeys cChildren ∈ cs := List.mem_iff_getElem?.mpr ⟨i, _hc⟩
    refine lt_of_le_of_lt ?_ (heightOf_mem_lt hmem)
    first
      | exact le_of_eq (congrArg heightOf _hcc)
      | exact heightOf_le_of_children_subset (List.take_subset _ _)
      | exact heightOf_le_of_children_subset (List.drop_subset _ _)

/-- The initial read checks root fullness. -/
def insertRootIO (t x : Nat) (tr : BTree) : Result :=
  if rootKeyCount tr = 2 * t - 1 then
    frame ⟨1,3,0⟩ id (insert t x (splitRoot t tr))
  else
    frame ⟨1,0,0⟩ id (insert t x tr)

theorem insert_spec (t x : Nat) (tr : BTree) :
    (insert t x tr).tree = insertNonFull t x tr ∧
    (insert t x tr).counts.total ≤ 5 * insertCost t x tr := by
  induction tr using insertCost.induct (t := t) (x := x) with
  | case1 ks cs hempty =>
    simp [insert, insertNonFull, insertCost, hempty, Counts.total]
  | case2 ks cs hne i hnone =>
    simp only [i] at hnone
    rw [insert, insertNonFull, insertCost]
    simp only [if_neg hne]
    iterate 3
      split
      case h_2 =>
        rename_i c hc
        rw [hnone] at hc
        contradiction
    exact ⟨rfl, by simp [Counts.total]⟩
  | case3 ks cs hne i cKeys cChildren hsome hfull median hlt hsome2 ih =>
    simp only [i] at hsome
    simp only [median] at hlt
    rw [insert, insertNonFull, insertCost]
    simp only [if_neg hne]
    iterate 3
      split
      · rename_i he
        rw [hsome] at he
        contradiction
      rename_i c hc
      obtain rfl : c = node cKeys cChildren := Option.some.inj (hc.symm.trans hsome)
      dsimp only
      rw [if_pos hfull, if_pos hlt]
    simp only [frame, splitCost, Counts.total, ih.1, true_and] at ih ⊢
    omega
  | case4 ks cs hne i cKeys cChildren hsome hfull median hnlt hsome2 ih =>
    simp only [i] at hsome
    simp only [median] at hnlt
    rw [insert, insertNonFull, insertCost]
    simp only [if_neg hne]
    iterate 3
      split
      · rename_i he
        rw [hsome] at he
        contradiction
      rename_i c hc
      obtain rfl : c = node cKeys cChildren := Option.some.inj (hc.symm.trans hsome)
      dsimp only
      rw [if_pos hfull, if_neg hnlt]
    simp only [frame, splitCost, Counts.total, ih.1, true_and] at ih ⊢
    omega
  | case5 ks cs hne i cKeys cChildren hsome hnfull hsome2 ih =>
    simp only [i] at hsome
    rw [insert, insertNonFull, insertCost]
    simp only [if_neg hne]
    iterate 3
      split
      · rename_i he
        rw [hsome] at he
        contradiction
      rename_i c hc
      obtain rfl : c = node cKeys cChildren := Option.some.inj (hc.symm.trans hsome)
      dsimp only
      rw [if_neg hnfull]
    simp only [frame, descendCost, Counts.total, ih.1, true_and] at ih ⊢
    omega

theorem insertRootIO_spec (t x : Nat) (tr : BTree) :
    (insertRootIO t x tr).tree = insertRoot t x tr ∧
    (insertRootIO t x tr).counts.total ≤ 5 * insertRootCost t x tr + 1 := by
  unfold insertRootIO insertRoot insertRootCost
  split
  · obtain ⟨he,hb⟩ := insert_spec t x (splitRoot t tr)
    simp [frame, he, Counts.total] at hb ⊢
    omega
  · obtain ⟨he,hb⟩ := insert_spec t x tr
    simp [frame, he, Counts.total] at hb ⊢
    omega

theorem insertRootIO_le_height (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormed t tr) :
    (insertRootIO t x tr).counts.total ≤ 5 * (heightOf tr + 3) + 1 := by
  have h := (insertRootIO_spec t x tr).2
  have hh := insertRootCost_le_height t x ht hwf
  omega

/-- Execute a rightmost (predecessor) or leftmost (successor) walk. -/
def extreme (right : Bool) : BTree → Nat × Nat
  | node ks cs =>
    if _h : cs.isEmpty then (if right then ks.getLast! else ks.head!, 1)
    else
      let r := extreme right (if right then cs.getLast! else cs.head!)
      (r.1, 1 + r.2)
termination_by tr => heightOf tr
decreasing_by
  have hne : cs ≠ [] := by intro h; simp [h] at _h
  split
  · exact heightOf_mem_lt (getLast!_mem hne)
  · exact heightOf_mem_lt (head!_mem hne)

theorem extreme_spec (right : Bool) (tr : BTree) :
    (extreme right tr).1 = (if right then maxKey tr else minKey tr) ∧
    (extreme right tr).2 ≤ heightOf tr + 1 := by
  induction tr using extreme.induct (right := right) with
  | case1 ks cs h =>
    have he := List.isEmpty_iff.mp h
    simp [extreme, he]
  | case2 ks cs h ih =>
    have hn : cs ≠ [] := by intro he; simp [he] at h
    have hh : heightOf (if right then cs.getLast! else cs.head!) < heightOf (node ks cs) := by
      split
      · exact heightOf_mem_lt (getLast!_mem hn)
      · exact heightOf_mem_lt (head!_mem hn)
    cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at ih hh ⊢
    · rw [extreme, dif_neg h, minKey_internal (Bool.eq_false_of_not_eq_true h)]
      simp only [Bool.false_eq_true, ↓reduceIte, ih.1, true_and]
      omega
    · rw [extreme, dif_neg h, maxKey_internal (Bool.eq_false_of_not_eq_true h)]
      simp only [↓reduceIte, ih.1, true_and]
      omega


/-- One recursive call per branch. A replacement key is read once and shared
between the parent update and the recursive call, including on deep trees. -/
def delete (t x : Nat) : BTree → Result
  | node ks cs =>
    let leaf := Result.mk (node (sortedRemove x ks) []) ⟨1,1,0⟩
    let unchanged := Result.mk (node ks cs) ⟨1,0,0⟩
    if cs.isEmpty then leaf
    else
      let i := findChild ks x
      let setChild := fun j c => node ks (cs.set j c)
      let splice := fun j c =>
        node (ks.take j ++ ks.drop (j + 1)) (cs.take j ++ [c] ++ cs.drop (j + 2))
      let repair := fun j sep l r => node (ks.set j sep) ((cs.set j l).set (j + 1) r)
      if _hiPos : 0 < i then
        let ki := i - 1
        match _hk : ks[ki]? with
        | none => unchanged
        | some k =>
          if _hkeq : k = x then
            match _hcl : cs[ki]? with
            | none => unchanged
            | some leftChild =>
              match _hcr : cs[ki + 1]? with
              | none => unchanged
              | some rightChild =>
                if t ≤ numKeys leftChild then
                  let p := extreme true leftChild
                  frame ⟨3,1,p.2⟩ (fun r => node (ks.set ki p.1) (cs.set ki r))
                    (delete t p.1 leftChild)
                else if t ≤ numKeys rightChild then
                  let p := extreme false rightChild
                  frame ⟨3,1,p.2⟩ (fun r => node (ks.set ki p.1) (cs.set (ki + 1) r))
                    (delete t p.1 rightChild)
                else
                  frame (mergeCost 1) (splice ki) (delete t x (mergeNodes leftChild k rightChild))
          else
            match _hc : cs[i]? with
            | none => unchanged
            | some child =>
              if t ≤ numKeys child then frame descendCost (setChild i) (delete t x child)
              else
                match _hls : cs[i - 1]? with
                | none => unchanged
                | some leftSib =>
                  if t ≤ numKeys leftSib then
                    let rot := rotateLeft leftSib k child
                    frame (borrowCost 1) (repair ki rot.2.1 rot.1) (delete t x rot.2.2)
                  else
                    match _hrs : cs[i + 1]? with
                    | none =>
                      frame (mergeCost 1) (splice ki) (delete t x (mergeNodes leftSib k child))
                    | some rightSib =>
                      if t ≤ numKeys rightSib then
                        match _hsep : ks[i]? with
                        | none => unchanged
                        | some sep =>
                          let rot := rotateRight child sep rightSib
                          frame (borrowCost 2) (fun r => node (ks.set i rot.2.1)
                            ((cs.set i r).set (i + 1) rot.2.2)) (delete t x rot.1)
                      else
                        frame (mergeCost 2) (splice ki) (delete t x (mergeNodes leftSib k child))
      else
        match _hc : cs[0]? with
        | none => unchanged
        | some child =>
          if t ≤ numKeys child then frame descendCost (setChild 0) (delete t x child)
          else
            match _hrs : cs[1]? with
            | none => unchanged
            | some rightSib =>
              match _hsep : ks[0]? with
              | none => unchanged
              | some sep =>
                if t ≤ numKeys rightSib then
                  let rot := rotateRight child sep rightSib
                  frame (borrowCost 1) (fun r => node (ks.set 0 rot.2.1)
                    ((cs.set 0 r).set 1 rot.2.2)) (delete t x rot.1)
                else
                  frame (mergeCost 1) (splice 0) (delete t x (mergeNodes child sep rightSib))
termination_by tr => heightOf tr
decreasing_by
  all_goals
    first
      | exact heightOf_mem_lt (List.mem_iff_getElem?.mpr ⟨_, _hc⟩)
      | exact heightOf_mem_lt (List.mem_iff_getElem?.mpr ⟨_, _hcl⟩)
      | exact heightOf_mem_lt (List.mem_iff_getElem?.mpr ⟨_, _hcr⟩)
      | first
          | rw [heightOf_mergeNodes_eq_max]
          | apply lt_of_le_of_lt (heightOf_rotateLeft_right_le _ _ _)
          | apply lt_of_le_of_lt (heightOf_rotateRight_left_le _ _ _)
        apply max_lt
        all_goals
          apply heightOf_mem_lt
          first
            | exact List.mem_of_getElem? _hc
            | exact List.mem_of_getElem? _hls
            | exact List.mem_of_getElem? _hrs
            | exact List.mem_of_getElem? _hcl
            | exact List.mem_of_getElem? _hcr

variable {t x i k : Nat} {b : Bool} {ks : List Nat} {cs : List BTree}
  {tr child left right : BTree}

private def ExtremeKey (x : Nat) (tr : BTree) : Prop :=
  (∀ y ∈ keysOf tr, y ≤ x) ∨ (∀ y ∈ keysOf tr, x ≤ y)

private theorem child_le (ks : List Nat) (hc : child ∈ cs) :
    keyBag child ≤ keyBag (node ks cs) := by
  have h := (List.singleton_sublist.mpr hc).flatMap keysOf
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  simp only [keyBag, keysOf]
  exact Multiset.coe_le.mpr ((h.trans (List.sublist_append_right ks _)).subperm)

private theorem merged_le (hk : ks[i]? = some k)
    (hl : cs[i]? = some left) (hr : cs[i+1]? = some right) :
    keyBag (mergeNodes left k right) ≤ keyBag (node ks cs) := by
  have he := spliceMerged_keyBag_balance (newMerged := mergeNodes left k right) hk hl hr
  have he' := add_right_cancel he
  rw [← he']
  apply child_le
  simp

private theorem rotatedRight_le (hk : ks[i]? = some k)
    (hl : cs[i]? = some left) (hr : cs[i+1]? = some right) :
    keyBag (rotateRight left k right).1 ≤ keyBag (node ks cs) := by
  have h := merged_le hk hl hr
  rw [mergeNodes_keyBag, ← rotateRight_keyBag] at h
  exact le_trans ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)) h

private theorem rotatedLeft_le (hk : ks[i]? = some k)
    (hl : cs[i]? = some left) (hr : cs[i+1]? = some right) :
    keyBag (rotateLeft left k right).2.2 ≤ keyBag (node ks cs) := by
  have h := merged_le hk hl hr
  rw [mergeNodes_keyBag, ← rotateLeft_keyBag] at h
  exact le_trans (Multiset.le_add_left _ _) h

private theorem not_extreme (ht : 2 ≤ t) (hw : NodeWF t b (node ks cs))
    (hk : ks[i]? = some k) (hl : cs[i]? = some left) (hr : cs[i+1]? = some right)
    (hu : (keyBag (node ks cs)).Nodup) : ¬ ExtremeKey k (node ks cs) := by
  obtain ⟨lw,rw',_,bl,br⟩ := hw.adjacent_children hk hl hr
  have hlk := maxKey_mem left (lw.nonRoot_allKeysPos ht)
  have hrk := minKey_mem right (rw'.nonRoot_allKeysPos ht)
  have hn := Multiset.nodup_of_le (merged_le hk hl hr) hu
  rw [mergeNodes_keyBag, add_comm (keyBag left), add_assoc, Multiset.singleton_add,
    Multiset.nodup_cons, Multiset.mem_add] at hn
  rintro (h | h)
  · have he := le_antisymm (h _ (Multiset.mem_of_le
      (child_le ks (List.mem_of_getElem? hr)) (Multiset.mem_coe.mpr hrk))) (br _ hrk)
    exact hn.1 (Or.inr (he ▸ Multiset.mem_coe.mpr hrk))
  · have he := le_antisymm (bl _ hlk) (h _ (Multiset.mem_of_le
      (child_le ks (List.mem_of_getElem? hl)) (Multiset.mem_coe.mpr hlk)))
    exact hn.1 (Or.inl (he ▸ Multiset.mem_coe.mpr hlk))

private structure Budget (x : Nat) (tr : BTree) (c : Counts) : Prop where
  core : c.reads + c.writes ≤ 7 * (heightOf tr + 1)
  walks : c.helperReads ≤ (heightOf tr + 1)^2
  unique : (keyBag tr).Nodup → c.helperReads ≤ heightOf tr ∧
    (ExtremeKey x tr → c.helperReads = 0)

private theorem down {c : Counts} (h : Budget x child c)
    (hh : heightOf child < heightOf tr) (hle : keyBag child ≤ keyBag tr)
    (r w : Nat) (hcost : r + w ≤ 7) :
    Budget x tr ⟨r + c.reads, w + c.writes, 0 + c.helperReads⟩ := by
  constructor
  · have := h.core
    dsimp
    omega
  · simpa using h.walks.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hh.le) 2)
  · intro hu
    obtain ⟨h1,h2⟩ := h.unique (Multiset.nodup_of_le hle hu)
    simp only [zero_add]
    refine ⟨h1.trans hh.le, fun hx => h2 ?_⟩
    exact hx.imp (fun he y hy => he y (Multiset.mem_of_le hle (Multiset.mem_coe.mpr hy)))
      (fun he y hy => he y (Multiset.mem_of_le hle (Multiset.mem_coe.mpr hy)))

private theorem replacement {c : Counts} {y visits : Nat} (h : Budget y child c)
    (hh : heightOf child < heightOf tr) (hle : keyBag child ≤ keyBag tr)
    (hs : visits ≤ heightOf child + 1) (he : ExtremeKey y child)
    (hn : (keyBag tr).Nodup → ¬ ExtremeKey x tr) :
    Budget x tr ⟨3 + c.reads, 1 + c.writes, visits + c.helperReads⟩ := by
  constructor
  · have := h.core
    dsimp
    omega
  · dsimp
    have hsq := Nat.pow_le_pow_left hh 2
    nlinarith [h.walks]
  · intro hu
    have hz := (h.unique (Multiset.nodup_of_le hle hu)).2 he
    simp only [hz, add_zero]
    exact ⟨hs.trans hh, fun hx => (hn hu hx).elim⟩

private theorem delete_spec (t : Nat) (ht : 2 ≤ t) (x : Nat) (tr : BTree) :
    ∀ b, NodeWF t b tr →
      (delete t x tr).tree = composedDelete t x tr ∧ Budget x tr (delete t x tr).counts := by
  induction x, tr using composedDelete.induct (t := t) <;> intro b hw
  case case1 =>
    rename_i x ks cs hleaf
    rw [delete, composedDelete, if_pos hleaf, if_pos hleaf]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp
    omega
  case case2 =>
    rename_i ks cs hne sep left right ready i pos ki hk hl hr ih
    simp only [i] at pos
    simp only [ki, i] at hk hl hr
    have hm := List.mem_of_getElem? hl
    have hw' := hw.child hm
    obtain ⟨eq,hb⟩ := ih false hw'
    obtain ⟨he,hc⟩ := extreme_spec true left
    simp only [↓reduceIte] at he
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hl, hr]
    simp only [↓reduceDIte, ready, ↓reduceIte, he, frame, eq]
    refine ⟨by trivial, replacement hb (heightOf_mem_lt hm) (child_le ks hm) hc
      (.inl (maxKey_ge _ hw'.sorted hw'.childBounded (hw'.nonRoot_allKeysPos ht)))
      (not_extreme ht hw hk hl hr)⟩
  case case3 =>
    rename_i ks cs hne sep left right notReady ready i pos ki hk hl hr ih
    simp only [i] at pos
    simp only [ki, i] at hk hl hr
    have hm := List.mem_of_getElem? hr
    have hw' := hw.child hm
    obtain ⟨eq,hb⟩ := ih false hw'
    obtain ⟨he,hc⟩ := extreme_spec false right
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hl, hr]
    simp only [↓reduceDIte, notReady, ready, ↓reduceIte, he, frame, eq]
    refine ⟨by trivial, replacement hb (heightOf_mem_lt hm) (child_le ks hm) hc
      (.inr (minKey_le _ hw'.sorted hw'.childBounded (hw'.nonRoot_allKeysPos ht)))
      (not_extreme ht hw hk hl hr)⟩
  case case4 =>
    rename_i ks cs hne sep left right lnr rnr merged i pos ki hk hl hr ih
    simp only [i] at pos
    simp only [ki, i] at hk hl hr
    obtain ⟨lw,rw',hh,bl,br⟩ := hw.adjacent_children hk hl hr
    have hm := mergeNodes_recursiveTarget ht lw rw' lnr rnr hh bl br
    obtain ⟨eq,hb⟩ := ih false hm.1
    have hlt : heightOf merged < heightOf (node ks cs) :=
      hm.2.2.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hl))
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hl, hr]
    simp only [merged] at eq
    simp only [↓reduceDIte, lnr, rnr, ↓reduceIte, frame, eq]
    exact ⟨by trivial, down hb hlt (merged_le hk hl hr) 3 2 (by decide)⟩
  case case7 =>
    rename_i x ks cs hne i pos ki sep hk neq child hc ready ih
    simp only [i] at pos hc
    simp only [ki, i] at hk
    have hm := List.mem_of_getElem? hc
    obtain ⟨eq,hb⟩ := ih false (hw.child hm)
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hc]
    simp only [neq, ready, ↓reduceDIte, ↓reduceIte, frame, eq]
    exact ⟨by trivial, down hb (heightOf_mem_lt hm) (child_le ks hm) 2 1 (by decide)⟩
  case case8 =>
    rename_i x ks cs hne i pos ki sep hk neq child hc cnr left hl ready sep2 hk2 ih
    simp only [i] at pos hc hl hk2
    simp only [ki, i] at hk
    obtain rfl := Option.some.inj (hk.symm.trans hk2)
    have he : findChild ks x - 1 + 1 = findChild ks x := by omega
    have hc' : cs[findChild ks x - 1 + 1]? = some child := by rwa [he]
    obtain ⟨lw,cw,hh,bl,bc⟩ := hw.adjacent_children hk hl hc'
    have hrot := rotateLeft_nodeWF ht lw cw ready
      (numKeys_eq_t_sub_one_of_not_ready cw.occupancy cnr) hh bl bc
    obtain ⟨eq,hb⟩ := ih false hrot.2.1
    have hlt : heightOf (rotateLeft left sep child).2.2 < heightOf (node ks cs) :=
      hrot.2.2.2.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hc))
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hc, hl]
    simp only [neq, cnr, ready, ↓reduceDIte, ↓reduceIte, frame, eq, he]
    exact ⟨by trivial, down hb hlt (rotatedLeft_le hk hl hc') 3 3 (by decide)⟩
  case case10 =>
    rename_i x ks cs hne i pos ki old hk neq child hc cnr left hl lnr right hr ready sep hsep ih
    simp only [i] at pos hc hl hr hsep
    simp only [ki, i] at hk
    obtain ⟨cw,rw',hh,bc,br⟩ := hw.adjacent_children hsep hc hr
    have hrot := rotateRight_nodeWF ht cw rw'
      (numKeys_eq_t_sub_one_of_not_ready cw.occupancy cnr) ready hh bc br
    obtain ⟨eq,hb⟩ := ih false hrot.1
    have hlt : heightOf (rotateRight child sep right).1 < heightOf (node ks cs) :=
      hrot.2.2.1.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hc))
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hc, hl, hr, hsep]
    simp only [neq, cnr, lnr, ready, ↓reduceDIte, ↓reduceIte, frame, eq]
    exact ⟨by trivial, down hb hlt (rotatedRight_le hsep hc hr) 4 3 (by decide)⟩
  case case12 =>
    rename_i x ks cs hne i pos ki sep hk neq child hc cnr left hl lnr right hr rnr sep2 hk2 ih
    simp only [i] at pos hc hl hr hk2
    simp only [ki, i] at hk
    obtain rfl := Option.some.inj (hk.symm.trans hk2)
    have he : findChild ks x - 1 + 1 = findChild ks x := by omega
    have he' : findChild ks x - 1 + 2 = findChild ks x + 1 := by omega
    have hc' : cs[findChild ks x - 1 + 1]? = some child := by rwa [he]
    obtain ⟨lw,cw,hh,bl,bc⟩ := hw.adjacent_children hk hl hc'
    have hm := mergeNodes_recursiveTarget ht lw cw lnr cnr hh bl bc
    obtain ⟨eq,hb⟩ := ih false hm.1
    have hlt : heightOf (mergeNodes left sep child) < heightOf (node ks cs) :=
      hm.2.2.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hl))
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hc, hl, hr]
    simp only [neq, cnr, lnr, rnr, ↓reduceDIte, ↓reduceIte, frame, eq, he, he']
    exact ⟨by trivial, down hb hlt (merged_le hk hl hc') 4 2 (by decide)⟩
  case case14 =>
    rename_i x ks cs hne i pos ki sep hk neq child hc cnr left hl lnr hr sep2 hk2 ih
    simp only [i] at pos hc hl hr hk2
    simp only [ki, i] at hk
    obtain rfl := Option.some.inj (hk.symm.trans hk2)
    have he : findChild ks x - 1 + 1 = findChild ks x := by omega
    have he' : findChild ks x - 1 + 2 = findChild ks x + 1 := by omega
    have hc' : cs[findChild ks x - 1 + 1]? = some child := by rwa [he]
    obtain ⟨lw,cw,hh,bl,bc⟩ := hw.adjacent_children hk hl hc'
    have hm := mergeNodes_recursiveTarget ht lw cw lnr cnr hh bl bc
    obtain ⟨eq,hb⟩ := ih false hm.1
    have hlt : heightOf (mergeNodes left sep child) < heightOf (node ks cs) :=
      hm.2.2.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hl))
    rw [delete, composedDelete]
    simp only [if_neg hne, pos, ↓reduceDIte]
    rw [hk, hc, hl, hr]
    simp only [neq, cnr, lnr, ↓reduceDIte, ↓reduceIte, frame, eq, he, he']
    exact ⟨by trivial, down hb hlt (merged_le hk hl hc') 3 2 (by decide)⟩
  case case29 =>
    rename_i x ks cs hne i neg child hc ready ih
    simp only [i] at neg
    have hm := List.mem_of_getElem? hc
    obtain ⟨eq,hb⟩ := ih false (hw.child hm)
    rw [delete, composedDelete]
    simp only [if_neg hne, neg, ↓reduceDIte]
    rw [hc]
    simp only [ready, ↓reduceDIte, ↓reduceIte, frame, eq]
    exact ⟨by trivial, down hb (heightOf_mem_lt hm) (child_le ks hm) 2 1 (by decide)⟩
  case case30 =>
    rename_i x ks cs hne i neg child hc cnr right hr ready sep hk ih
    simp only [i] at neg
    obtain ⟨cw,rw',hh,bc,br⟩ := hw.adjacent_children hk hc hr
    have hrot := rotateRight_nodeWF ht cw rw'
      (numKeys_eq_t_sub_one_of_not_ready cw.occupancy cnr) ready hh bc br
    obtain ⟨eq,hb⟩ := ih false hrot.1
    have hlt : heightOf (rotateRight child sep right).1 < heightOf (node ks cs) :=
      hrot.2.2.1.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hc))
    rw [delete, composedDelete]
    simp only [if_neg hne, neg, ↓reduceDIte]
    rw [hc, hr, hk]
    simp only [cnr, ready, ↓reduceDIte, ↓reduceIte, frame, eq]
    exact ⟨by trivial, down hb hlt (rotatedRight_le hk hc hr) 3 3 (by decide)⟩
  case case32 =>
    rename_i x ks cs hne i neg child hc cnr right hr rnr sep hk ih
    simp only [i] at neg
    obtain ⟨cw,rw',hh,bc,br⟩ := hw.adjacent_children hk hc hr
    have hm := mergeNodes_recursiveTarget ht cw rw' cnr rnr hh bc br
    obtain ⟨eq,hb⟩ := ih false hm.1
    have hlt : heightOf (mergeNodes child sep right) < heightOf (node ks cs) :=
      hm.2.2.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hc))
    rw [delete, composedDelete]
    simp only [if_neg hne, neg, ↓reduceDIte]
    rw [hc, hr, hk]
    simp [cnr, rnr, frame, eq]
    exact down hb hlt (merged_le hk hc hr) 3 2 (by decide)
  all_goals
    exfalso
    try dsimp only at *
    first
      | apply findChild_predecessor_none_absurd
        · assumption
        · assumption
      | apply hw.findChild_leftSibling_none_absurd
        · assumption
      | apply hw.findChild_none_absurd
        · assumption
      | have hrel := hw.children_rel
        have htwo := hw.two_le_children_of_not_empty ht (by simp_all)
        simp_all [List.getElem?_eq_some_iff]
        all_goals
          obtain ⟨hindex, _⟩ := ‹∃ h : _ < _, _›
          omega

/-- A root contraction changes the root pointer once. -/
def contractWrite : BTree → Nat
  | node [] [_] => 1
  | _ => 0

theorem contractWrite_le (tr : BTree) : contractWrite tr ≤ 1 := by
  unfold contractWrite
  split <;> decide

def deleteRootIO (t x : Nat) (tr : BTree) : Result :=
  let r := delete t x tr
  frame ⟨1, contractWrite r.tree, 0⟩ normalizeRoot r

theorem deleteRootIO_eq (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormed t tr) :
    (deleteRootIO t x tr).tree = composedDeleteRoot t x tr := by
  simp only [deleteRootIO, frame, (delete_spec t ht x tr true hwf.nodeWF).1, composedDeleteRoot]

/-- Ordinary reads and writes include root normalization. The last counter
records every read on a predecessor or successor walk. -/
theorem deleteRootIO_counts (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormed t tr) :
    let c := (deleteRootIO t x tr).counts
    c.reads + c.writes ≤ 7 * (heightOf tr + 1) + 2 ∧
    c.helperReads ≤ (heightOf tr + 1)^2 ∧
    (UniqueKeys tr → c.helperReads ≤ heightOf tr) := by
  have hb := (delete_spec t ht x tr true hwf.nodeWF).2
  simp only [deleteRootIO, frame, zero_add]
  refine ⟨?_, hb.walks, fun hu => (hb.unique (Multiset.coe_nodup.mpr hu)).1⟩
  have := hb.core
  have := contractWrite_le (delete t x tr).tree
  omega

/-- Distinct keys imply at most one walk, even after borrowing or merging. -/
theorem deleteRootIO_le_height (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormedUnique t tr) :
    (deleteRootIO t x tr).counts.total ≤ 8 * heightOf tr + 9 := by
  obtain ⟨hc,_,hu⟩ := deleteRootIO_counts t x ht hwf.1
  have := hu hwf.2
  unfold Counts.total
  omega

theorem deleteRootIO_le_height_multiset (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormed t tr) :
    (deleteRootIO t x tr).counts.total ≤
      7 * (heightOf tr + 1) + 2 + (heightOf tr + 1)^2 :=
  let h := deleteRootIO_counts t x ht hwf
  Nat.add_le_add h.1 h.2.1

/-- The counters and the key permutation refer to the same updated tree. -/
theorem insertRootIO_correct (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormed t tr) :
    let r := insertRootIO t x tr
    (keysOf r.tree).Perm (keysOf tr ++ [x]) ∧ WellFormed t r.tree ∧
    r.counts.total ≤ 5 * diskAccessBound t (totalKeys tr) + 1 := by
  obtain ⟨he,hb⟩ := insertRootIO_spec t x tr
  obtain ⟨hp,hw,_⟩ := insertRoot_correct t x ht hwf
  dsimp only
  rw [he]
  refine ⟨hp,hw,?_⟩
  have := insertRootCost_le_diskAccessBound t ht hwf x
  omega

/-- Key-bag semantics and a logarithmic page bound for unique keys. -/
theorem deleteRootIO_correct (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormedUnique t tr) :
    let r := deleteRootIO t x tr
    keyBag r.tree = (keyBag tr).erase x ∧ WellFormedUnique t r.tree ∧
    r.counts.total ≤ 8 * diskAccessBound t (totalKeys tr) := by
  dsimp only
  rw [deleteRootIO_eq t x ht hwf.1]
  refine ⟨composedDeleteRoot_keyBag t x ht hwf.1, composedDeleteRoot_wellFormedUnique t x ht hwf, ?_⟩
  have h := deleteRootIO_le_height t x ht hwf
  have := wellFormed_height_log_bound t ht hwf.1
  unfold diskAccessBound
  omega

end CLRS.Chapter18.BTree.PageIO
