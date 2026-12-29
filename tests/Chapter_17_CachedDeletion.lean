import CLRSLean.FourthEdition.Chapter_17
import CLRSLean.Audit.Axioms
#assert_axioms CLRS.Chapter14.AugmentationExecution.delete_refines
#assert_axioms CLRS.Chapter14.AugmentationExecution.delete_maintenanceCost_log_bound
#assert_axioms CLRS.Chapter14.AugmentationExecution.extractMin_refines
#assert_axioms CLRS.Chapter14.AugmentationExecution.merge_refines
#assert_axioms CLRS.Chapter14.AugmentationExecution.delete_wellAugmented
#assert_axioms CLRS.Chapter14.AugmentationExecution.delete_counts

open CLRS.Chapter14 CLRS.Chapter13
open AugmentationExecution

private def leaf (c : Color) (x : Nat) : AugmentedRBTree Nat Nat :=
  .node c .empty x 1 .empty

private def rightBranch : AugmentedRBTree Nat Nat :=
  .node .black (.node .black (leaf .red 5) 6 2 .empty) 8 4 (leaf .black 9)

private def sample : AugmentedRBTree Nat Nat :=
  .node .black (.node .black (leaf .black 1) 2 3 (leaf .black 3)) 4 8 rightBranch

private theorem valid : AugmentedRBTree.WellAugmented (sizeAug Nat) sample := by
  simp [sample, rightBranch, leaf, AugmentedRBTree.WellAugmented,
    AugmentedRBTree.realAug, sizeAug]

private theorem shape : RBTree.RedBlackShape (AugmentedRBTree.toRB sample) := by
  simp [sample, rightBranch, leaf, AugmentedRBTree.toRB, RBTree.RedBlackShape,
    RBTree.RootBlack, RBTree.NoRedRed, RBTree.BalancedBlackHeight, RBTree.blackHeight]

private def removeKey (x : Nat) := delete (sizeAug Nat) x AugmentedRBTree.natLt sample

example (x : Nat) : (removeKey x).tree = AugmentedRBTree.delete (sizeAug Nat) x AugmentedRBTree.natLt sample ∧
    maintenanceCost 2 1 (removeKey x) ≤ 126 := by
  refine ⟨CLRS.Chapter14.AugmentationExecution.delete_refines _ _ _ valid, ?_⟩
  exact (CLRS.Chapter14.AugmentationExecution.delete_maintenanceCost_log_bound
    (sizeAug Nat) x AugmentedRBTree.natLt sample shape 2 1).trans
    (show _ ≤ 126 by native_decide)

-- The successor is reached by two left edges inside the right subtree.
example : (extractMin (sizeAug Nat) rightBranch).1 = 5 ∧
    AugmentedRBTree.storedAug (sizeAug Nat) (removeKey 4).tree = 7 ∧
    AugmentedRBTree.storedAug (sizeAug Nat) (removeKey 13).tree = 8 := by native_decide

-- The same red sibling case in both directions charges an actual rotation.
private def sibling : AugmentedRBTree Nat Nat :=
  .node .red (leaf .black 2) 3 3 (leaf .black 4)

example : (repairLeft (sizeAug Nat) .empty 1 sibling).rotations = 1 ∧
    (repairRight (sizeAug Nat) sibling 5 .empty).rotations = 1 := by native_decide
