import CLRSLean.FourthEdition.Chapter_12
import CLRSLean.Audit.Axioms
#assert_axioms CLRS.Chapter12.BSTree.ParentDeletion.execute_correct
#assert_axioms CLRS.Chapter12.BSTree.ParentDeletion.extract_correct
#assert_axioms CLRS.Chapter12.BSTree.ParentDeletion.execute_absent

open CLRS.Chapter12 CLRS.Chapter12.BSTree
open CLRS.Chapter12.BSTree.ParentDeletion

private def sample : Handle :=
  ⟨⟨Std.HashMap.ofList [
    (1, ⟨4, some 2, some 3, none⟩),
    (2, ⟨2, none, none, some 1⟩),
    (3, ⟨9, some 4, none, some 1⟩),
    (4, ⟨6, none, some 5, some 3⟩),
    (5, ⟨7, none, none, some 4⟩),
    (99, ⟨99, some 1, none, some 88⟩)]⟩, some 1⟩

private def tree : BSTree := .node (.node .empty 2 .empty) 4
  (.node (.node .empty 6 (.node .empty 7 .empty)) 9 .empty)

private theorem valid : Represents sample tree {1,2,3,4,5} := by
  have leaf (i k p : Nat) (h : sample.store.get i = some ⟨k, none, none, some p⟩) :
      ParentDeletion.Repr sample.store (some p) (some i) (.node .empty k .empty) {i} := by
    simpa using ParentDeletion.Repr.node h (.nil (some i)) (.nil (some i)) (by simp) (by simp) (by simp)
  have h4 : ParentDeletion.Repr sample.store (some 3) (some 4)
      (.node .empty 6 (.node .empty 7 .empty)) {4,5} := by
    simpa using ParentDeletion.Repr.node
      (show sample.store.get 4 = some ⟨6, none, some 5, some 3⟩ by native_decide)
      (.nil (some 4)) (leaf 5 7 4 (by native_decide)) (by simp) (by decide) (by simp)
  have h3 : ParentDeletion.Repr sample.store (some 1) (some 3)
      (.node (.node .empty 6 (.node .empty 7 .empty)) 9 .empty) {3,4,5} := by
    simpa using ParentDeletion.Repr.node
      (show sample.store.get 3 = some ⟨9, some 4, none, some 1⟩ by native_decide)
      h4 (.nil (some 3)) (by decide) (by simp) (by simp)
  rw [show ({1,2,3,4,5} : Finset Nat) = Insert.insert 1 (({2} : Finset Nat) ∪ {3,4,5}) by decide]
  exact ParentDeletion.Repr.node
    (show sample.store.get 1 = some ⟨4, some 2, some 3, none⟩ by native_decide)
    (leaf 2 2 1 (by native_decide)) h3 (by decide) (by decide) (by decide)

private theorem ordered : Ordered tree := by
  simp [tree, Ordered, AllLt, AllGt, InTree]

example (x : Nat) : (execute x sample).store.get 99 = sample.store.get 99 ∧
    ∃ G ⊆ ({1,2,3,4,5} : Finset Nat), Represents (execute x sample) (delete x tree) G := by
  obtain ⟨_, fr, rep⟩ := CLRS.Chapter12.BSTree.ParentDeletion.execute_correct valid ordered x
  exact ⟨fr 99 (by decide), rep⟩

example (i : Nat) : (execute 8 sample).store.get i = sample.store.get i :=
  (execute_absent valid (x := 8) (by simp [tree, InTree])).2 i

-- The successor 6 rises to the root. Its old right child 7 moves under 9.
example : let h := execute 4 sample
    h.root = some 4 ∧ h.store.get 4 = some ⟨6, some 2, some 3, none⟩ ∧
    h.store.get 2 = some ⟨2, none, none, some 4⟩ ∧
    h.store.get 3 = some ⟨9, some 5, none, some 4⟩ ∧
    h.store.get 5 = some ⟨7, none, none, some 3⟩ := by native_decide

example : (execute 9 sample).store.get 4 = some ⟨6, none, some 5, some 1⟩ := by native_decide
