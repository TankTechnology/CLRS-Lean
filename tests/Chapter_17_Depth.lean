import CLRSLean.FourthEdition.Chapter_17

open CLRS.Chapter14 CLRS.Chapter13
namespace AugmentationDepth

section
open OSRBTree
private def tree (leftSize : Nat) : OSRBTree :=
  .node .black (.node .red .empty 2 leftSize .empty) 5 3 (.node .red .empty 8 1 .empty)

private theorem shape (n : Nat) : (tree n).toRB.RedBlackShape := by
  simp [tree, toRB, RBTree.RedBlackShape, RBTree.RootBlack, RBTree.NoRedRed,
    RBTree.BalancedBlackHeight, RBTree.blackHeight]

-- The path bound depends on the color shape even when the cache is wrong.
example : (tree 1).osRankCost 0 ≤ 5 ∧ (tree 99).osRankCost 5 ≤ 5 ∧
    (tree 1).osRankCost 0 = 2 ∧ (tree 99).osRankCost 5 = 1 :=
  ⟨CLRS.Chapter14.OSRBTree.osRankCost_log_bound _ 0 (shape 1),
    osRankCost_log_bound _ 5 (shape 99), by decide⟩

example : ¬ (toRB (.node .black (.node .black .empty 2 1 .empty) 5 2 .empty)).RedBlackShape :=
  by simp [toRB, RBTree.RedBlackShape, RBTree.BalancedBlackHeight, RBTree.blackHeight]

example : (tree 1).osSelect? 0 = some 2 ∧ (tree 1).osSelect? 1 = some 5 ∧
    (tree 1).osSelect? 2 = some 8 ∧ (tree 1).osSelect? 3 = none ∧
    (tree 99).osSelect? 1 ≠ (tree 99).rankSelect? 1 := by
  have hs : WellSized (tree 1) := by simp [tree, WellSized, realSize]
  simp only [CLRS.Chapter14.OSRBTree.osSelect?_eq_rankSelect?_of_wellSized hs]
  decide
end

section
open AugmentedRBTree
private def sized : AugmentedRBTree Nat Nat :=
  .node .black (.node .red .empty 2 1 .empty) 5 3 (.node .red .empty 8 1 .empty)

example : storedAug (sizeAug Nat) (del (sizeAug Nat) 5 natLt sized) = 2 ∧
    storedAug (sizeAug Nat) (del (sizeAug Nat) 4 natLt sized) = 3 := by
  have h : WellAugmented (sizeAug Nat) sized := by
    simp [sized, WellAugmented, realAug, sizeAug]
  have ht (x : Nat) := CLRS.Chapter14.AugmentedRBTree.wellAugmented_del (sizeAug Nat) x natLt h
  rw [storedAug_eq_realAug_of_wellAugmented _ (ht 5), storedAug_eq_realAug_of_wellAugmented _ (ht 4)]
  native_decide

private def intervals : AugmentedRBTree Interval Nat :=
  .node .black .empty (0,1) 10 (.node .red .empty (0,10) 10 .empty)
private def index := intervals.toIntervalTree
private theorem ordered : IntervalTree.IsBST index := by
  simp [index, intervals, toIntervalTree, IntervalTree.IsBST, IntervalTree.allLowLE,
    IntervalTree.allLowGE, IntervalTree.keys, AugmentedTree.keys, Interval.low]
private theorem augmented : IntervalTree.WellAugmented index := by
  apply wellAugmented_toIntervalTree
  simp [intervals, WellAugmented, realAug, IntervalTree.maxHighAug, Interval.high]

-- Equal lower endpoints, a nested query, a closed endpoint and an outside miss.
example (i : Interval) (h : index.intervalSearch? (5,5) = some i) :
    i = (0,10) ∧ index.hasOverlap (10,10) ∧ ¬ index.hasOverlap (11,11) := by
  have spec := CLRS.Chapter14.IntervalTree.intervalSearch?_spec ordered augmented
  have witness := (spec (5,5)).2 i h
  refine ⟨?_, ?_, (spec (11,11)).1.mp (by decide)⟩
  · have hi := witness.1
    simp [index, intervals, toIntervalTree, IntervalTree.keys, AugmentedTree.keys] at hi
    rcases hi with rfl | heq
    · exact False.elim ((by decide : Interval.overlaps (0,1) (5,5) ≠ true) witness.2)
    · exact heq
  · by_contra absent
    exact (by decide : index.intervalSearch? (10,10) ≠ none) ((spec (10,10)).1.mpr absent)

example : index.intervalSearch? (5,5) = some (0,10) ∧
    index.intervalSearchCost (5,5) ≤ 3 ∧ index.intervalSearchCost (10,10) ≤ 3 ∧
    index.intervalSearchCost (11,11) ≤ 3 := by
  have hs : intervals.toRB_low.RedBlackShape := by
    simp [intervals, toRB_low, RBTree.RedBlackShape, RBTree.RootBlack, RBTree.NoRedRed,
      RBTree.BalancedBlackHeight, RBTree.blackHeight]
  have h (q : Interval) := CLRS.Chapter14.intervalSearchCost_log_bound intervals q hs
  exact ⟨rfl, h _, h _, h _⟩
end
end AugmentationDepth
