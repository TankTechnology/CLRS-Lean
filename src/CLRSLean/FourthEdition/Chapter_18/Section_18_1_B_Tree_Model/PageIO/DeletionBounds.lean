import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO.Deletion
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.ExactReassembly
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Repair

/-!
# Page bounds for B-tree deletion

The proof tracks ordinary reads and writes separately from replacement
walks. Key-bag inclusion lets the argument follow a recursive call through
a merge or a borrow. The public bounds distinguish unique keys from the
more general case in which an internal separator can occur repeatedly.
-/

namespace CLRS.Chapter18.BTree.PageIO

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

/-! ## Bounds preserved by a recursive call

A child or a repaired node inherits uniqueness and extremality from its
parent by key-bag inclusion. A replacement starts a new descent at an
extreme key. For distinct keys this rules out any further replacement.
-/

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

/-! ## Agreement with composed deletion

The induction follows the verified deletion procedure, simultaneously
checking the rebuilt tree and the cost in each reachable branch.
-/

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

/-! ## Root normalization and public bounds -/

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

end CLRS.Chapter18.BTree.PageIO
