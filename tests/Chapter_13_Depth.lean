import CLRSLean.FourthEdition.Chapter_13

open CLRS.Chapter13 CLRS.Chapter13.RBTree
namespace RedBlackDepth

private def leaf (c : Color) (k : Nat) := node c empty k empty
private theorem valid (c : Color) : RedRootedRB (leaf c 7) := by
  simp [leaf, RedRootedRB, NoRedRed, RootBlack, BalancedBlackHeight]

-- The black deficit is conditional on a nonempty black root.
example : (del 7 (leaf .black 7)).blackHeight + 1 = 1 ∧
    (del 7 (leaf .red 7)).blackHeight = 0 ∧ (del 7 empty).blackHeight = 0 := by
  have hb := CLRS.Chapter13.RBTree.del_invariant (x := 7) (valid .black)
  have hr := del_invariant (x := 7) (valid .red)
  exact ⟨hb.2.2.1 rfl (by decide), (hr.2.2.2 (by simp [leaf, RootBlack])).1, rfl⟩

private def bent := node .black (node .red empty 1 (leaf .red 2)) 3 empty

example : InTree 2 (insertFixupLocal .leftRight bent) ∧
    ¬ InTree 4 (insertFixupLocal .leftRight bent) ∧
    insertFixupLocal .leftRight bent = node .black (leaf .red 1) 2 (leaf .red 3) := by
  have cert (q : Nat) := CLRS.Chapter13.RBTree.insertFixupLocal_leftRight_certificate q
    (w := 1) (x := 2) (y := 3) redBlackShape_empty redBlackShape_empty
    redBlackShape_empty redBlackShape_empty rfl rfl rfl
  exact ⟨(cert 2).membership.mpr (by simp [InTree]),
    fun h => (by simp [bent, leaf, InTree] : ¬ InTree 4 bent) ((cert 4).membership.mp h), rfl⟩

-- The inorder sequence property allows duplicates and requires no ordering.
private def repeated := node .black (leaf .red 2) 2 (leaf .red 5)

example : repeated.splitMin.1 = 2 ∧ repeated.splitMin.2.keys = [2,5] := by
  have h := CLRS.Chapter13.RBTree.keys_splitMin_cons (t := repeated) (by decide)
  exact List.cons.inj (show repeated.splitMin.1 :: repeated.splitMin.2.keys = [2,2,5] from h)

example : (leaf .red 9).splitMin.2.keys = [] :=
  (List.cons.inj (show (leaf .red 9).splitMin.1 :: (leaf .red 9).splitMin.2.keys = [9]
    from keys_splitMin_cons (by decide))).2

open RBStore (nil)

-- An ordered interior rotation with the pivot's right child transferred.
private def heap : RBStore where
  root := 4
  node i := match i with
    | 1 => some ⟨50, .red, 2, 0, 4⟩
    | 2 => some ⟨30, .black, 0, 3, 1⟩
    | 3 => some ⟨40, .red, 0, 0, 2⟩
    | 4 => some ⟨20, .black, 5, 1, 0⟩
    | 5 => some ⟨10, .black, 0, 0, 4⟩
    | _ => none

private theorem leafAt {p i k : Nat} {c : Color}
    (hi : i ≠ nil) (hp : p ≠ i) (hg : heap.get i = some ⟨k, c, 0, 0, p⟩) :
    StoreReprAt heap p i (leaf c k) {i} := by
  simpa [leaf] using StoreReprAt.node hi hg rfl (.empty i) (.empty i)
    (by simp) (by simp) (by simp) (by simpa using hp)

example : Represents (rotateRightP heap 1).1
    (.node .black (leaf .black 10) 20
      (.node .black .empty 30 (.node .red (leaf .red 40) 50 .empty))) := by
  have hb : StoreReprAt heap 2 3 (leaf .red 40) {3} := leafAt (by decide) (by decide) rfl
  have hs : StoreReprAt heap 4 5 (leaf .black 10) {5} := leafAt (by decide) (by decide) rfl
  have hp : StoreReprAt heap 1 2 (.node .black .empty 30 (leaf .red 40)) {2,3} := by
    simpa using StoreReprAt.node (n := ⟨30, .black, 0, 3, 1⟩)
      (by decide) (by rfl) rfl (.empty 2) hb (by simp) (by decide) (by simp) (by decide)
  have ht : StoreReprAt heap 4 1
      (.node .red (.node .black .empty 30 (leaf .red 40)) 50 .empty) {1,2,3} := by
    simpa using StoreReprAt.node (n := ⟨50, .red, 2, 0, 4⟩)
      (by decide) (by rfl) rfl hp (.empty 1) (by decide) (by simp) (by simp) (by decide)
  have ctx : RotationContext heap 4 1 {1,2,3} 0 4 {4,5,1,2,3}
      (fun t => .node .black (leaf .black 10) 20 t) := by
    simpa [Finset.union_assoc, Finset.insert_comm] using RotationContext.right
      (n := ⟨20, .black, 5, 1, 0⟩) (.hole 4 1 {1,2,3} (by simp [nil]))
      (by decide) (by rfl) rfl hs ht (by decide) (by decide) (by decide) (by decide)
      (by decide) (fun _ => rfl)
  exact CLRS.Chapter13.rotateRightP_refines_context rfl ht ctx

example : (rotateRightP heap 1).1.get 3 = some ⟨40, .red, 0, 0, 1⟩ ∧
    (rotateRightP heap 1).1.get 5 = heap.get 5 ∧ (rotateRightP heap 1).1.get nil = none :=
  by decide

end RedBlackDepth
