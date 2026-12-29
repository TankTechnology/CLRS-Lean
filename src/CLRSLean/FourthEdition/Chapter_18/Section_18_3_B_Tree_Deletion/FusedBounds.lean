import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Fused
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.ExactReassembly
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Preservation
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.Search

/-!
# Correctness and page bound for fused deletion

The induction tracks a logical target. Ordinary deletion permits an absent
target. In either extraction mode the target occurs in the subtree and
bounds every other key there. Both properties survive the local repair
before descent, even when some keys equal the separator.
-/

namespace CLRS.Chapter18.BTree.PageIO.Fused

variable {ks : List Nat} {cs : List BTree} {t x j sep : Nat} {b : Bool}
  {p l r c : BTree} {q : Request} {go : Recur (node ks cs)}

private def Target (x : Nat) (p : BTree) : Request → Prop
  | .key k => k = x
  | .first => x ∈ keysOf p ∧ ∀ y ∈ keysOf p, x ≤ y
  | .last => x ∈ keysOf p ∧ ∀ y ∈ keysOf p, y ≤ x

private theorem Target.descend (h : Target x p q) (sub : KeysSubset c p)
    (route : x ∈ keysOf p → x ∈ keysOf c) : Target x c q := by
  cases q with
  | key => exact h
  | first => exact ⟨route h.1, fun y hy => h.2 y (sub y hy)⟩
  | last => exact ⟨route h.1, fun y hy => h.2 y (sub y hy)⟩

private structure Post (t : Nat) (b : Bool) (x : Nat) (p : BTree) (z : Reply) : Prop where
  key : z.key = x
  bag : keyBag z.result.tree = (keyBag p).erase x
  wf : RawDeleteResult t b z.result.tree
  height : heightOf z.result.tree = heightOf p
  cost : z.result.counts.total ≤ 6 * heightOf p + 2

private theorem Post.sub {z : Reply} (h : Post t b x p z) : KeysSubset z.result.tree p := by
  intro y hy
  have hle : keyBag z.result.tree ≤ keyBag p := h.bag ▸ Multiset.erase_le x _
  exact Multiset.mem_coe.mp (Multiset.mem_of_le hle (Multiset.mem_coe.mpr hy))

private theorem frame_le {z : Reply} {cost : Counts} {build : BTree → BTree}
    (h : Post t false x c z) (d : heightOf c < heightOf p) (localCost : cost.total ≤ 6) :
    (frame cost build z.result).counts.total ≤ 6 * heightOf p + 2 := by
  have := h.cost
  simp only [frame, Counts.total] at *
  omega

private def Calls {p : BTree} (t : Nat) (go : Recur p) : Prop :=
  ∀ (c : BTree) (d : heightOf c < heightOf p) (q : Request) (x : Nat),
    NodeWF t false c → DeleteReady t false c → Target x c q → Post t false x c (go c d q)

private theorem childSub (hc : c ∈ cs) : KeysSubset c (node ks cs) := by
  intro y hy
  simp only [keysOf, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨c,hc,hy⟩

private theorem mergeSub (hk : ks[j]? = some sep)
    (hl : cs[j]? = some l) (hr : cs[j+1]? = some r) :
    KeysSubset (mergeNodes l sep r) (node ks cs) := by
  intro y hy
  rcases (mem_keysOf_mergeNodes l sep r y).mp hy with h | rfl | h
  · exact childSub (List.mem_of_getElem? hl) _ h
  · simp only [keysOf, List.mem_append]
    exact Or.inl (List.mem_of_getElem? hk)
  · exact childSub (List.mem_of_getElem? hr) _ h

private theorem descend (calls : Calls t go) (hw : NodeWF t b (node ks cs))
    (target : Target x (node ks cs) q) (hc : cs[j]? = some c)
    (ready : t ≤ numKeys c) (route : x ∈ keysOf (node ks cs) → x ∈ keysOf c) :
    Post t b x (node ks cs) ((go c (heightOf_mem_lt (List.mem_of_getElem? hc)) q).rebuild
      ⟨3,1,0⟩ (fun ch => node ks (cs.set j ch))) := by
  have cm := List.mem_of_getElem? hc
  have d : heightOf c < heightOf (node ks cs) := heightOf_mem_lt cm
  have z := calls c d q x (hw.child cm) (.inr ready) (target.descend (childSub cm) route)
  have packet := replaceChild_packet hw hc z.wf z.height z.sub
  exact ⟨z.key, replaceChild_keyBag_erase hc route z.bag,
    rawDeleteResult_of_nodeWF packet.1, packet.2.1,
    frame_le z d (cost := ⟨3,1,0⟩) (by decide)⟩

private theorem merged (ht : 2 ≤ t) (calls : Calls t go)
    (hw : NodeWF t b (node ks cs)) (ready : DeleteReady t b (node ks cs))
    (target : Target x (node ks cs) q)
    (hk : ks[j]? = some sep) (hl : cs[j]? = some l) (hr : cs[j+1]? = some r)
    (al : ¬ t ≤ numKeys l) (ar : ¬ t ≤ numKeys r)
    (route : x ∈ keysOf (node ks cs) → x ∈ keysOf (mergeNodes l sep r)) :
    Post t b x (node ks cs)
      ((go (mergeNodes l sep r) (by
        rw [heightOf_mergeNodes_eq_max]
        exact max_lt (heightOf_mem_lt (List.mem_of_getElem? hl))
          (heightOf_mem_lt (List.mem_of_getElem? hr))) q).rebuild (mergeCost 1) (splice ks cs j)) := by
  obtain ⟨lw,rw',hh,bl,br⟩ := hw.adjacent_children hk hl hr
  obtain ⟨wf,rd,dh⟩ := mergeNodes_recursiveTarget ht lw rw' al ar hh bl br
  have d : heightOf (mergeNodes l sep r) < heightOf (node ks cs) :=
    dh.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hl))
  have z := calls _ d q x wf rd (target.descend (mergeSub hk hl hr) route)
  have packet := spliceMerged_packet hw ready hk hl hr z.wf z.height z.sub
  exact ⟨z.key, spliceMerged_keyBag_erase hk hl hr route z.bag, packet.1,
    packet.2.1, frame_le z d (cost := mergeCost 1) (by decide)⟩

private theorem left (ht : 2 ≤ t) (calls : Calls t go)
    (hw : NodeWF t b (node ks cs)) (ready : DeleteReady t b (node ks cs))
    (target : Target x (node ks cs) q)
    (hk : ks[j]? = some sep) (hl : cs[j]? = some l) (hr : cs[j+1]? = some r)
    (route : x ∈ keysOf (node ks cs) → x ∈ keysOf l) :
    Post t b x (node ks cs) (pair t go (.left q) j sep l r hl hr) := by
  unfold pair
  dsimp only
  split
  · exact descend calls hw target hl ‹_› route
  rename_i al
  split
  · rename_i ar
    obtain ⟨lw,rw',hh,bl,br⟩ := hw.adjacent_children hk hl hr
    have small := numKeys_eq_t_sub_one_of_not_ready lw.occupancy al
    have rot := rotateRight_nodeWF ht lw rw' small ar hh bl br
    have d : heightOf (rotateRight l sep r).1 < heightOf (node ks cs) :=
      rot.2.2.1.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hl))
    have sub : KeysSubset (rotateRight l sep r).1 (node ks cs) := by
      intro y hy
      exact mergeSub hk hl hr y ((mem_keysOf_mergeNodes l sep r y).mpr
        ((mem_keysOf_rotateRight l sep r y).mp (.inl hy)))
    have z := calls _ d q x rot.1 (rotateRight_repaired_deleteReady ht small ar)
      (target.descend sub (fun h => mem_rotateRight_left_of_mem_left l sep r (route h)))
    have packet := rotateRight_reassembly_packet ht hw hk hl hr small ar z.wf z.height z.sub
    exact ⟨z.key, rotateRight_reassembly_keyBag_erase hk hl hr route z.bag,
      rawDeleteResult_of_nodeWF packet.1, packet.2.1, frame_le z d (cost := borrowCost 1) (by decide)⟩
  · rename_i ar
    exact merged ht calls hw ready target hk hl hr al ar
      (fun h => (mem_keysOf_mergeNodes l sep r x).mpr (.inl (route h)))

private theorem right (ht : 2 ≤ t) (calls : Calls t go)
    (hw : NodeWF t b (node ks cs)) (ready : DeleteReady t b (node ks cs))
    (target : Target x (node ks cs) q)
    (hk : ks[j]? = some sep) (hl : cs[j]? = some l) (hr : cs[j+1]? = some r)
    (route : x ∈ keysOf (node ks cs) → x ∈ keysOf r) :
    Post t b x (node ks cs) (pair t go (.right q) j sep l r hl hr) := by
  unfold pair
  dsimp only
  split
  · exact descend calls hw target hr ‹_› route
  rename_i ar
  split
  · rename_i al
    obtain ⟨lw,rw',hh,bl,br⟩ := hw.adjacent_children hk hl hr
    have small := numKeys_eq_t_sub_one_of_not_ready rw'.occupancy ar
    have rot := rotateLeft_nodeWF ht lw rw' al small hh bl br
    have d : heightOf (rotateLeft l sep r).2.2 < heightOf (node ks cs) :=
      rot.2.2.2.trans_lt (heightOf_mem_lt (List.mem_of_getElem? hr))
    have sub : KeysSubset (rotateLeft l sep r).2.2 (node ks cs) := by
      intro y hy
      exact mergeSub hk hl hr y ((mem_keysOf_mergeNodes l sep r y).mpr
        ((mem_keysOf_rotateLeft l sep r y).mp (.inr (.inr hy))))
    have z := calls _ d q x rot.2.1 (rotateLeft_repaired_deleteReady ht al small)
      (target.descend sub (fun h => mem_rotateLeft_right_of_mem_right l sep r (route h)))
    have packet := rotateLeft_reassembly_packet ht hw hk hl hr al small z.wf z.height z.sub
    exact ⟨z.key, rotateLeft_reassembly_keyBag_erase hk hl hr route z.bag,
      rawDeleteResult_of_nodeWF packet.1, packet.2.1, frame_le z d (cost := borrowCost 1) (by decide)⟩
  · rename_i al
    exact merged ht calls hw ready target hk hl hr al ar
      (fun h => (mem_keysOf_mergeNodes l sep r x).mpr (.inr (.inr (route h))))

private theorem hit (ht : 2 ≤ t) (calls : Calls t go)
    (hw : NodeWF t b (node ks cs)) (ready : DeleteReady t b (node ks cs))
    (hk : ks[j]? = some sep) (hl : cs[j]? = some l) (hr : cs[j+1]? = some r) :
    Post t b sep (node ks cs) (pair t go .hit j sep l r hl hr) := by
  unfold pair
  dsimp only
  obtain ⟨lw,rw',_⟩ := hw.adjacent_children hk hl hr
  split
  · rename_i al
    have d : heightOf l < heightOf (node ks cs) := heightOf_mem_lt (List.mem_of_getElem? hl)
    have pos := lw.nonRoot_allKeysPos ht
    have z := calls l d .last (maxKey l) lw (.inr al)
      ⟨maxKey_mem l pos, maxKey_ge l lw.sorted lw.childBounded pos⟩
    have packet := replacePredecessor_packet ht hw hk hl z.wf z.height z.sub
    rw [z.key]
    exact ⟨rfl, replacePredecessor_keyBag_erase ht hw hk hl z.bag,
      rawDeleteResult_of_nodeWF packet.1, packet.2.1, frame_le z d (cost := ⟨3,1,0⟩) (by decide)⟩
  rename_i al
  split
  · rename_i ar
    have d : heightOf r < heightOf (node ks cs) := heightOf_mem_lt (List.mem_of_getElem? hr)
    have pos := rw'.nonRoot_allKeysPos ht
    have z := calls r d .first (minKey r) rw' (.inr ar)
      ⟨minKey_mem r pos, minKey_le r rw'.sorted rw'.childBounded pos⟩
    have packet := replaceSuccessor_packet ht hw hk hr z.wf z.height z.sub
    rw [z.key]
    exact ⟨rfl, replaceSuccessor_keyBag_erase ht hw hk hr z.bag,
      rawDeleteResult_of_nodeWF packet.1, packet.2.1, frame_le z d (cost := ⟨3,1,0⟩) (by decide)⟩
  · rename_i ar
    exact merged ht calls hw ready (q := .key sep) (x := sep) rfl hk hl hr al ar
      (fun _ => (mem_keysOf_mergeNodes l sep r sep).mpr (.inr (.inl rfl)))

private theorem visit_eq (branch : Branch) (hk : ks[j]? = some sep)
    (hl : cs[j]? = some l) (hr : cs[j+1]? = some r) :
    visit t go branch j = pair t go branch j sep l r hl hr := by
  unfold visit
  split
  · rename_i _ _ _ _ eh el er
    obtain rfl := Option.some.inj (eh.symm.trans hk)
    obtain rfl := Option.some.inj (el.symm.trans hl)
    obtain rfl := Option.some.inj (er.symm.trans hr)
    rfl
  · simp_all

private theorem atFirst (ht : 2 ≤ t) (calls : Calls t go)
    (hw : NodeWF t b (node ks cs)) (ready : DeleteReady t b (node ks cs))
    (hne : cs ≠ []) (target : Target x (node ks cs) q)
    (route : ∀ c, cs[0]? = some c → x ∈ keysOf (node ks cs) → x ∈ keysOf c) :
    Post t b x (node ks cs) (visit t go (.left q) 0) := by
  have len := hw.children_rel.resolve_left hne
  have pos := hw.two_le_children_of_not_empty ht hne
  obtain ⟨s,hk⟩ := getElem?_exists_of_lt (show 0 < ks.length by omega)
  obtain ⟨l,hl⟩ := hw.leftChild_exists_of_key hne hk
  obtain ⟨r,hr⟩ := hw.rightChild_exists_of_key hne hk
  rw [visit_eq _ hk hl hr]
  exact left ht calls hw ready target hk hl hr (route l hl)

private theorem atNext (ht : 2 ≤ t) (calls : Calls t go)
    (hw : NodeWF t b (node ks cs)) (ready : DeleteReady t b (node ks cs))
    (hne : cs ≠ []) (target : Target x (node ks cs) q)
    (hj : 0 < j) (hbound : j ≤ ks.length)
    (route : ∀ c, cs[j]? = some c → x ∈ keysOf (node ks cs) → x ∈ keysOf c) :
    Post t b x (node ks cs) (visit t go (.right q) (j-1)) := by
  obtain ⟨s,hk⟩ := getElem?_pred_exists hj hbound
  obtain ⟨l,hl⟩ := hw.leftChild_exists_of_key hne hk
  obtain ⟨r,hr⟩ := hw.rightChild_exists_of_key hne hk
  rw [visit_eq _ hk hl hr]
  exact right ht calls hw ready target hk hl hr (route r (by simpa [Nat.sub_add_cancel hj] using hr))

private theorem leaf (hw : NodeWF t b (node ks [])) (ready : DeleteReady t b (node ks []))
    {recLeaf : Recur (node ks [])} (target : Target x (node ks []) q) :
    Post t b x (node ks []) (step t recLeaf q) := by
  have eq : leafKey ks q = x := by
    cases q with
    | key => exact target
    | first =>
      have hm : x ∈ ks := by simpa [keysOf] using target.1
      have hp := List.length_pos_of_mem hm
      have hs := hw.sorted
      unfold Sorted at hs
      exact le_antisymm (head!_le_of_pairwise hs.1 hp hm)
        (target.2 _ (by simp only [keysOf, List.mem_append]; exact .inl (head!_mem (List.ne_nil_of_mem hm))))
    | last =>
      have hm : x ∈ ks := by simpa [keysOf] using target.1
      have hp := List.length_pos_of_mem hm
      have hs := hw.sorted
      unfold Sorted at hs
      exact le_antisymm (target.2 _ (by simp only [keysOf, List.mem_append]; exact .inl (getLast!_mem (List.ne_nil_of_mem hm))))
        (le_getLast!_of_pairwise hs.1 hp hm)
  have packet := deleteLeaf_packet (x := x) hw ready
  simp only [step, List.isEmpty_nil, ↓reduceIte, eq]
  refine ⟨rfl, ?_, packet.2.1, packet.2.2, ?_⟩
  · simpa [keyBag, keysOf] using sortedRemove_keyBag x ks
  · simp [Counts.total]

private theorem internal (ht : 2 ≤ t) (calls : Calls t go)
    (hw : NodeWF t b (node ks cs)) (ready : DeleteReady t b (node ks cs))
    (hne : cs ≠ []) (target : Target x (node ks cs) q) :
    Post t b x (node ks cs) (step t go q) := by
  have hn : cs.isEmpty = false := by cases cs <;> simp_all
  have len := hw.children_rel.resolve_left hne
  have two := hw.two_le_children_of_not_empty ht hne
  have pos := hw.allKeysPos ht (show 0 < ks.length by omega)
  have hs := hw.sorted
  unfold Sorted at hs
  simp only [step, hn, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | key k =>
    change k = x at target
    subst k
    dsimp only
    by_cases member : x ∈ ks
    · have hk := (findChild_pos_and_pred_eq_of_mem hs.1 member).2
      obtain ⟨l,hl⟩ := hw.leftChild_exists_of_key hne hk
      obtain ⟨r,hr⟩ := hw.rightChild_exists_of_key hne hk
      rw [if_pos member, visit_eq _ hk hl hr]
      exact hit ht calls hw ready hk hl hr
    · rw [if_neg member]
      split
      · rename_i hz
        apply atFirst ht calls hw ready hne (q := .key x) (x := x) rfl
        intro c hc
        exact findChild_selected_child_mem hs.1 hw.childBounded member (by rwa [hz])
      · rename_i hz
        apply atNext ht calls hw ready hne (q := .key x) (x := x) rfl (Nat.pos_of_ne_zero hz) (findChild_le ks x)
        exact fun _ hc => findChild_selected_child_mem hs.1 hw.childBounded member hc
  | first =>
    have eq := le_antisymm (target.2 _ (minKey_mem _ pos))
      (minKey_le _ hw.sorted hw.childBounded pos _ target.1)
    apply atFirst ht calls hw ready hne target
    intro c hc _
    rw [eq, minKey_internal hn, head!_eq_getElem (show 0 < cs.length by omega),
      (List.getElem?_eq_some_iff.mp hc).choose_spec]
    exact minKey_mem c ((hw.child (List.mem_of_getElem? hc)).nonRoot_allKeysPos ht)
  | last =>
    have eq := le_antisymm (maxKey_ge _ hw.sorted hw.childBounded pos _ target.1)
      (target.2 _ (maxKey_mem _ pos))
    apply atNext ht calls hw ready hne target (by omega) le_rfl
    intro c hc _
    rw [eq, maxKey_internal hn, getLast!_eq_getElem (show 0 < cs.length by omega)]
    have hc' : cs[cs.length - 1]? = some c := by simpa [len] using hc
    rw [(List.getElem?_eq_some_iff.mp hc').choose_spec]
    exact maxKey_mem c ((hw.child (List.mem_of_getElem? hc)).nonRoot_allKeysPos ht)

private theorem run_spec (ht : 2 ≤ t) (hw : NodeWF t b p)
    (ready : DeleteReady t b p) (target : Target x p q) :
    Post t b x p (run t q p) := by
  induction p using (measure heightOf).wf.induction generalizing b q x with
  | h p ih =>
    cases p with
    | node ks cs =>
      rw [run]
      by_cases h : cs = []
      · subst cs
        exact leaf hw ready target
      · apply internal ht _ hw ready h target
        intro child d req k wf rd tg
        exact ih child d wf rd tg

end CLRS.Chapter18.BTree.PageIO.Fused

namespace CLRS.Chapter18.BTree.PageIO

/-- Single-descent deletion preserves all B-tree invariants, removes exactly
one occurrence when present, and uses at most six operations per internal
level, two for the leaf and two for root normalization. -/
theorem deleteFused_correct (t x : Nat) (ht : 2 ≤ t) {tr : BTree} (hw : WellFormed t tr) :
    let z := deleteFused t x tr
    keyBag z.tree = (keyBag tr).erase x ∧ WellFormed t z.tree ∧
    z.counts.total ≤ 6 * heightOf tr + 4 := by
  have z := Fused.run_spec ht hw.nodeWF (deleteReady_root t tr) (x := x) (q := .key x) rfl
  refine ⟨?_, normalizeRoot_wellFormed ht z.wf, ?_⟩
  · simpa only [deleteFused, frame, keyBag, keysOf_normalizeRoot] using z.bag
  · have h := z.cost
    have w := contractWrite_le (Fused.run t (.key x) tr).result.tree
    simp only [deleteFused, frame, Counts.total] at h ⊢
    omega

end CLRS.Chapter18.BTree.PageIO
