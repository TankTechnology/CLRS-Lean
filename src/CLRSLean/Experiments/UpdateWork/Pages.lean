import CLRSLean.Experiments.Updates

/-!
# B-tree repair traces

A trace records the branch taken at each page along the search path.
For each split, borrow, merge, or replacement it retains the actual
sibling and helper work. Folding these events reproduces the three
chapter counters separately, including on unsuccessful deletions.
-/

namespace CLRS.Experiments.Updates.Pages

open Chapter18 BTree

/-- Events in root-to-leaf order. The Boolean on a replacement records a
predecessor (true) or successor (false). The natural number is the length
of that helper walk. Borrow and merge events record siblings inspected. -/
inductive Action where
  | search (pages : ℕ)
  | checkRoot
  | splitRoot
  | split
  | descend
  | borrow (siblings : ℕ)
  | merge (siblings : ℕ)
  | replace (predecessor : Bool) (helper : ℕ)
  | leaf
  | missing
  | deleteRoot (writes : ℕ)
  deriving Repr, DecidableEq

/-- Logical reads, writes and helper reads contributed by a single event. -/
def Action.io : Action → PageIO.Counts
  | .search pages => ⟨pages,0,0⟩
  | .checkRoot | .missing => ⟨1,0,0⟩
  | .splitRoot => ⟨1,3,0⟩
  | .split => PageIO.splitCost
  | .descend => PageIO.descendCost
  | .borrow siblings => PageIO.borrowCost siblings
  | .merge siblings => PageIO.mergeCost siblings
  | .replace _ helper => ⟨3,1,helper⟩
  | .leaf => ⟨1,1,0⟩
  | .deleteRoot writes => ⟨1,writes,0⟩

/-- Sum the three components independently. -/
def io : List Action → PageIO.Counts
  | [] => ⟨0,0,0⟩
  | a :: as =>
    let tail := io as
    ⟨a.io.reads + tail.reads,a.io.writes + tail.writes,a.io.helperReads + tail.helperReads⟩

/-- Trace splits of full children and the choice of subtree after a split. -/
def insertEvents (t x : Nat) : BTree → List Action
  | node ks cs =>
    if cs.isEmpty then [.leaf]
    else
      let i := findChild ks x
      match _hc : cs[i]? with
      | none => [.missing]
      | some c =>
        match _hcc : c with
        | node cKeys cChildren =>
          if cKeys.length = 2 * t - 1 then
            let median := cKeys.getD (t - 1) 0
            if x < median then
              .split :: insertEvents t x (node (cKeys.take (t - 1)) (cChildren.take t))
            else
              .split :: insertEvents t x (node (cKeys.drop t) (cChildren.drop t))
          else
            .descend :: insertEvents t x c
termination_by tr => heightOf tr
decreasing_by
  all_goals
    have hmem : node cKeys cChildren ∈ cs := List.mem_iff_getElem?.mpr ⟨i, _hc⟩
    refine lt_of_le_of_lt ?_ (heightOf_mem_lt hmem)
    first
      | exact le_of_eq (congrArg heightOf _hcc)
      | exact heightOf_le_of_children_subset (List.take_subset _ _)
      | exact heightOf_le_of_children_subset (List.drop_subset _ _)

/-- Trace the path after each repair, including replacement-key changes. -/
def deleteEvents (t x : Nat) : BTree → List Action
  | node ks cs =>
    if cs.isEmpty then [.leaf]
    else
      let i := findChild ks x
      if _hiPos : 0 < i then
        let ki := i - 1
        match _hk : ks[ki]? with
        | none => [.missing]
        | some k =>
          if _hkeq : k = x then
            match _hcl : cs[ki]? with
            | none => [.missing]
            | some leftChild =>
              match _hcr : cs[ki + 1]? with
              | none => [.missing]
              | some rightChild =>
                if t ≤ numKeys leftChild then
                  let p := PageIO.extreme true leftChild
                  .replace true p.2 :: deleteEvents t p.1 leftChild
                else if t ≤ numKeys rightChild then
                  let p := PageIO.extreme false rightChild
                  .replace false p.2 :: deleteEvents t p.1 rightChild
                else
                  .merge 1 :: deleteEvents t x (mergeNodes leftChild k rightChild)
          else
            match _hc : cs[i]? with
            | none => [.missing]
            | some child =>
              if t ≤ numKeys child then .descend :: deleteEvents t x child
              else
                match _hls : cs[i - 1]? with
                | none => [.missing]
                | some leftSib =>
                  if t ≤ numKeys leftSib then
                    .borrow 1 :: deleteEvents t x (rotateLeft leftSib k child).2.2
                  else
                    match _hrs : cs[i + 1]? with
                    | none =>
                      .merge 1 :: deleteEvents t x (mergeNodes leftSib k child)
                    | some rightSib =>
                      if t ≤ numKeys rightSib then
                        match _hsep : ks[i]? with
                        | none => [.missing]
                        | some sep =>
                          .borrow 2 :: deleteEvents t x (rotateRight child sep rightSib).1
                      else
                        .merge 2 :: deleteEvents t x (mergeNodes leftSib k child)
      else
        match _hc : cs[0]? with
        | none => [.missing]
        | some child =>
          if t ≤ numKeys child then .descend :: deleteEvents t x child
          else
            match _hrs : cs[1]? with
            | none => [.missing]
            | some rightSib =>
              match _hsep : ks[0]? with
              | none => [.missing]
              | some sep =>
                if t ≤ numKeys rightSib then
                  .borrow 1 :: deleteEvents t x (rotateRight child sep rightSib).1
                else
                  .merge 1 :: deleteEvents t x (mergeNodes child sep rightSib)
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


/-- The insertion events reconstruct all three counters independently. -/
theorem insertEvents_spec (d x : ℕ) (t : BTree) :
    io (insertEvents d x t) = (PageIO.insert d x t).counts := by
  induction t using PageIO.insert.induct (t := d) (x := x)
  all_goals rw [insertEvents,PageIO.insert]
  case case1 => rename_i h; rw [if_pos h,if_pos h]; rfl
  all_goals simp only [if_neg (show ¬_ = true from by assumption)]
  case case2 =>
    rename_i h
    iterate 2
      split
      case h_2 => rename_i c hc; rw [h] at hc; contradiction
    rfl
  all_goals
    rename_i h ih
    iterate 2
      split
      · rename_i hc
        rw [h] at hc
        contradiction
      rename_i c hc
      obtain rfl := Option.some.inj (hc.symm.trans h)
      simp +zetaDelta only [*,↓reduceIte]
    simp_all +zetaDelta only [io, Action.io, PageIO.frame]

set_option maxHeartbeats 600000 in
/-- The same equality holds for deletion, including the predecessor and successor walks. -/
theorem deleteEvents_spec (d x : ℕ) (t : BTree) :
    io (deleteEvents d x t) = (PageIO.delete d x t).counts := by
  induction x,t using PageIO.delete.induct (t := d)
  all_goals rw [deleteEvents,PageIO.delete]
  case case1 => rename_i h; rw [if_pos h,if_pos h]; rfl
  all_goals simp_all +zetaDelta only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
  case' case2 => rename_i hk; rw [hk]
  case' case3 => rename_i hk hl; rw [hk,hl]
  case' case4 => rename_i hk hl hr; rw [hk,hl,hr]
  case' case5 => rename_i hk hl hr ih; rw [hk,hl,hr]
  case' case6 => rename_i hk hl hr ih; rw [hk,hl,hr]
  case' case7 => rename_i hk hl hr ih; rw [hk,hl,hr]
  case' case8 => rename_i hk neq hc; rw [hk,hc]
  case' case9 => rename_i hk neq hc ready ih; rw [hk,hc]
  case' case10 => rename_i hk neq hc small hl; rw [hk,hc,hl]
  case' case11 => rename_i hk neq hc small hl ready ih; rw [hk,hc,hl]
  case' case12 => rename_i hk neq hc small hl smallL hr ih; rw [hk,hc,hl,hr]
  case' case13 => rename_i hk neq hc small hl smallL hr ready hs; rw [hk,hc,hl,hr,hs]
  case' case14 => rename_i hk neq hc small hl smallL hr ready hs ih; rw [hk,hc,hl,hr,hs]
  case' case15 => rename_i hk neq hc small hl smallL hr smallR ih; rw [hk,hc,hl,hr]
  case' case16 => rename_i hc; rw [hc]
  case' case17 => rename_i hc ready ih; rw [hc]
  case' case18 => rename_i hc small hr; rw [hc,hr]
  case' case19 => rename_i hc small hr hs; rw [hc,hr,hs]
  case' case20 => rename_i hc small hr hs ready ih; rw [hc,hr,hs]
  case' case21 => rename_i hc small hr hs smallR ih; rw [hc,hr,hs]

  all_goals simp_all +zetaDelta only [↓reduceIte, ↓reduceDIte, io, Action.io, PageIO.frame, Nat.add_zero]

end CLRS.Experiments.Updates.Pages
