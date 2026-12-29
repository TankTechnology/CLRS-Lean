import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO.Model
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.RunningTime

/-!
# Page costs of B-tree insertion

The insertion procedure chooses a child, splits it if full and descends
into one half. {lit}`insert_spec` proves that the resulting tree agrees with
{lit}`insertNonFull` and charges at most five page operations per descent step.
The root wrapper accounts for the initial fullness check and a possible
extra split.
-/

namespace CLRS.Chapter18.BTree.PageIO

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

end CLRS.Chapter18.BTree.PageIO
