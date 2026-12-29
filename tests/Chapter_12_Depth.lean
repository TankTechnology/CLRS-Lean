import CLRSLean.FourthEdition.Chapter_12

open CLRS.Chapter12 CLRS.Chapter12.BSTree CLRS.Probability
namespace BSTDepth

-- A stale parent field does not invalidate this downward representation.
private def store : Store := ((⟨∅⟩ : Store).set 1 ⟨3, some 2, none, none⟩).set 2
  ⟨1, none, none, some 99⟩

example (F : Finset Nat) :
    ¬ RepresentsW store (some 1) (node empty 3 (node empty 1 empty)) F := by
  have hl : RepresentsW store (some 2) (node empty 1 empty) {2} := by
    simpa using RepresentsW.node (s := store) (i := 2) (k := 1) (pp := some 99)
      (by native_decide) .nil .nil (by simp) (by simp) (by simp)
  have ht : RepresentsW store (some 1) (node (node empty 1 empty) 3 empty) {1,2} := by
    simpa using RepresentsW.node (s := store) (i := 1) (k := 3) (pp := none)
      (by native_decide) hl .nil (by decide) (by simp) (by simp)
  intro h
  cases CLRS.Chapter12.BSTree.RepresentsW.tree_unique ht h

-- The two ranks have different total depths over all six permutations.
example : (∑ π : Equiv.Perm (Fin 3), depth 0 (buildFromPerm π)) = 5 ∧
    (∑ π : Equiv.Perm (Fin 3), depth 1 (buildFromPerm π)) = 6 := by
  native_decide

example : fintypeExpect (fun π : Equiv.Perm (Fin 1) =>
    (depth 0 (buildFromPerm π) : ℝ)) ≤ 2 * (harmonic 1 : ℝ) :=
  CLRS.Chapter12.BSTree.expected_depth_le_two_harmonic (0 : Fin 1)

example : expectedHeight 0 ≤ 30 ∧
    expectedHeight 2 ≤ 30 * (1 + Real.log 2) := by
  constructor
  · simpa using CLRS.Chapter12.BSTree.expected_height_le_O_log 0
  · simpa using CLRS.Chapter12.BSTree.expected_height_le_O_log 2

example : (buildFromList []).height = 0 ∧ (buildFromList [0,1]).height = 2 ∧
    (buildFromList [1,0]).height = 2 ∧ (buildFromList [0,1,2]).height = 3 ∧
    (buildFromList [1,0,2]).height = 2 := by decide

private def chain := node empty 1 (node empty 2 (node empty 3 empty))
example : searchCost 4 chain ≤ 4 ∧ searchCost 4 chain = 4 ∧
    searchCost 1 chain = 1 ∧ searchCost 4 empty = 1 :=
  ⟨CLRS.Chapter12.BSTree.searchCost_le_height 4 chain, by decide⟩

private def tree : BSTree :=
  node (node empty 1 empty) 3 (node (node empty 5 (node empty 6 empty)) 7 empty)
private theorem ordered : Ordered tree := by
  simp [tree, Ordered, AllLt, AllGt, InTree]

example : predecessorZipper 5 tree = some 3 ∧ predecessorZipper 7 tree = some 6 ∧
    predecessorZipper 1 tree = none ∧ ¬ InTree 4 tree := by
  rw [CLRS.Chapter12.BSTree.predecessorZipper_eq_predecessor? 5 tree ordered
        ((search_eq_true_iff ordered).mp (by decide)),
      predecessorZipper_eq_predecessor? 7 tree ordered ((search_eq_true_iff ordered).mp (by decide)),
      predecessorZipper_eq_predecessor? 1 tree ordered ((search_eq_true_iff ordered).mp (by decide)),
      ← search_eq_true_iff ordered]
  decide

-- The successor's right child survives deletion. Deleting a missing key
-- preserves every query, including queries about that missing key.
example (y : Nat) : search 3 (delete 3 tree) ≠ true ∧ search 6 (delete 3 tree) = true ∧
    (search y (delete 4 tree) = true ↔ search y tree = true) := by
  unfold Ne
  rw [CLRS.Chapter12.BSTree.search_delete_eq_true_iff ordered,
      search_delete_eq_true_iff ordered, search_delete_eq_true_iff ordered]
  exact ⟨fun h => h.2 rfl, ⟨by decide, by decide⟩, fun h => h.1,
    fun h => ⟨h, fun e => by subst y; exact (by decide : search 4 tree ≠ true) h⟩⟩

end BSTDepth
