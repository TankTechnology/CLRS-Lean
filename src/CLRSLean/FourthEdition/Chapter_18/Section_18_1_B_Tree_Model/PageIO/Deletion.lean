import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO.Model
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Invariant

/-!
# B-tree deletion with page counters

The {lit}`extreme` walk returns both a replacement key and the number of pages
visited. {lit}`delete` shares the key between the parent and recursive call.
The root wrapper contracts an empty root with one child and charges the
pointer write once. The companion {lit}`DeletionBounds` module proves correctness
and bounds these counters.
-/

namespace CLRS.Chapter18.BTree.PageIO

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

end CLRS.Chapter18.BTree.PageIO
