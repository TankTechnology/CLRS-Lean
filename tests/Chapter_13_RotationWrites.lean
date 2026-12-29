import CLRSLean.FourthEdition.Chapter_13
import CLRSLean.Audit.Axioms
#assert_axioms CLRS.Chapter13.RotationWrites.left_correct
#assert_axioms CLRS.Chapter13.RotationWrites.right_correct
#assert_axioms CLRS.Chapter13.RotationWrites.left_missing
#assert_axioms CLRS.Chapter13.RotationWrites.right_missing

open CLRS.Chapter13 CLRS.Chapter13.RotationWrites

-- Indices 1 and 2 are the old and new subtree roots. Index 4 is the
-- optional parent. Middle index 0 skips the write and 3 enables it.
private def fixture (parent middle : Nat) (turnLeft fromLeft : Bool) : RBStore where
  root := if parent = 0 then 1 else 4
  node i := match i with
    | 1 => some ⟨10, .red, if turnLeft then 0 else 2, if turnLeft then 2 else 0, parent⟩
    | 2 => some ⟨20, .black, if turnLeft then middle else 0, if turnLeft then 0 else middle, 1⟩
    | 3 => some ⟨15, .red, 0, 0, 2⟩
    | 4 => some ⟨40, .black, if fromLeft then 1 else 0, if fromLeft then 0 else 1, 0⟩
    | _ => none

private def writes (s : RBStore) (l : Bool) := if l then left s 1 else right s 1

example (l a : Bool) : let s := fixture 0 0 l a
    (writes s l).length = 5 ∧ (replay s (writes s l)).root = 2 := by
  cases l <;> cases a <;> decide

example (l a : Bool) : let s := fixture 4 3 l a
    (writes s l).length = 6 ∧ (replay s (writes s l)).get 4 =
      some ⟨40, .black, if a then 2 else 0, if a then 0 else 2, 0⟩ ∧
    (replay s (writes s l)).get 3 = some ⟨15, .red, 0, 0, 1⟩ := by
  cases l <;> cases a <;> decide

example : left (fixture 0 0 false false) 1 = [] ∧ right (fixture 0 0 true false) 1 = [] ∧
    left (fixture 0 0 true false) 9 = [] := by decide

example {s : RBStore} {x F c A k d m C}
    (h : StoreReprAt s 0 x (.node c A k (.node d .empty m C)) F) (hx : s.root = x) :
    replay s (left s x) = (rotateLeftP s x).1 ∧ (left s x).length = 5 :=
  CLRS.Chapter13.RotationWrites.left_correct h (.hole _ _ _ (fun _ => hx))

example {s : RBStore} {x F c A k d m C e L j R}
    (h : StoreReprAt s 0 x (.node c (.node d A m (.node e L j R)) k C) F)
    (hx : s.root = x) :
    replay s (right s x) = (rotateRightP s x).1 ∧ (right s x).length = 6 :=
  CLRS.Chapter13.RotationWrites.right_correct h (.hole _ _ _ (fun _ => hx))

-- The middle pointer alone controls the count, independently of placement.
example (l a : Bool) : let atRoot := fixture 0 3 l a
    let interior := fixture 4 0 l a
    (writes atRoot l).length = 6 ∧ (replay atRoot (writes atRoot l)).root = 2 ∧
    (writes interior l).length = 5 ∧ (replay interior (writes interior l)).get 4 =
      some ⟨40, .black, if a then 2 else 0, if a then 0 else 2, 0⟩ := by
  cases l <;> cases a <;> decide
