import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_17

/-! # Chapter 17 flagship trust surface -/

#check CLRS.Chapter14.OSRBTree.osRank_eq_rankOf_of_wellSized
#check CLRS.Chapter14.augmentation_update_bound
#check CLRS.Chapter14.intervalSearchCost_log_bound

#assert_axioms CLRS.Chapter14.OSRBTree.osRank_eq_rankOf_of_wellSized
#assert_axioms CLRS.Chapter14.augmentation_update_bound
#assert_axioms CLRS.Chapter14.intervalSearchCost_log_bound

example :
    CLRS.Chapter14.OSRBTree.osRank
      (.node .black .empty 3 1 .empty) 4 = 1 := by
  decide

#check CLRS.Chapter14.OSRBTree.rankOf_eq_card_lt
#assert_axioms CLRS.Chapter14.OSRBTree.rankOf_eq_card_lt
#check CLRS.Chapter14.OSRBTree.osRank_eq_card_lt
#assert_axioms CLRS.Chapter14.OSRBTree.osRank_eq_card_lt
#check CLRS.Chapter14.OSRBTree.keys_nodup_of_bst
#assert_axioms CLRS.Chapter14.OSRBTree.keys_nodup_of_bst

#check CLRS.Chapter14.AugmentationExecution.insert_refines
#assert_axioms CLRS.Chapter14.AugmentationExecution.insert_refines
#check CLRS.Chapter14.AugmentationExecution.insert_toRB
#assert_axioms CLRS.Chapter14.AugmentationExecution.insert_toRB
#check CLRS.Chapter14.AugmentationExecution.insert_wellAugmented
#assert_axioms CLRS.Chapter14.AugmentationExecution.insert_wellAugmented
#check CLRS.Chapter14.AugmentationExecution.insert_counts
#assert_axioms CLRS.Chapter14.AugmentationExecution.insert_counts
#check CLRS.Chapter14.AugmentationExecution.insert_combineCalls_log_bound
#assert_axioms CLRS.Chapter14.AugmentationExecution.insert_combineCalls_log_bound
#check CLRS.Chapter14.AugmentationExecution.insert_rotations_log_bound
#assert_axioms CLRS.Chapter14.AugmentationExecution.insert_rotations_log_bound
#check CLRS.Chapter14.AugmentationExecution.insert_maintenanceCost_log_bound
#assert_axioms CLRS.Chapter14.AugmentationExecution.insert_maintenanceCost_log_bound
#check CLRS.Chapter14.AugmentationExecution.rotateLeft_counts
#assert_axioms CLRS.Chapter14.AugmentationExecution.rotateLeft_counts
#check CLRS.Chapter14.AugmentationExecution.rotateRight_counts
#assert_axioms CLRS.Chapter14.AugmentationExecution.rotateRight_counts

#check CLRS.Chapter14.AugmentedRBTree.mem_keys_interval_insert
#assert_axioms CLRS.Chapter14.AugmentedRBTree.mem_keys_interval_insert
#check CLRS.Chapter14.AugmentedRBTree.intervalBST_insert
#assert_axioms CLRS.Chapter14.AugmentedRBTree.intervalBST_insert
#check CLRS.Chapter14.AugmentedRBTree.isBST_toIntervalTree_insert
#assert_axioms CLRS.Chapter14.AugmentedRBTree.isBST_toIntervalTree_insert
#check CLRS.Chapter14.intervalSearch_insert_spec
#assert_axioms CLRS.Chapter14.intervalSearch_insert_spec
#check CLRS.Chapter14.intervalSearch_insert_finds
#assert_axioms CLRS.Chapter14.intervalSearch_insert_finds

open CLRS.Chapter14 in
example (q query : Interval) {t : AugmentedRBTree Interval Nat}
    (hB : IntervalTree.IsBST (AugmentedRBTree.toIntervalTree t))
    (hW : AugmentedRBTree.WellAugmented IntervalTree.maxHighAug t)
    (hq : Interval.overlaps q query = true) :
    ∃ i, IntervalTree.intervalSearch?
      (AugmentedRBTree.toIntervalTree
        (AugmentedRBTree.insert IntervalTree.maxHighAug AugmentedRBTree.intervalLt q t)) query = some i ∧
      (i = q ∨ i ∈ AugmentedRBTree.keys t) ∧ Interval.overlaps i query = true :=
  CLRS.Chapter14.intervalSearch_insert_finds q query hB hW hq

#check CLRS.Chapter14.intervalSearch_cachedInsert_spec
#assert_axioms CLRS.Chapter14.intervalSearch_cachedInsert_spec

-- §17.1 Dynamic order statistics
open CLRS.Chapter14 in
example {t : OSRBTree} :
    t.WellSized → t.toRB.BST → ∀ (x : ℕ), t.osRank x = {y ∈ t.keys.toFinset | y < x}.card :=
  CLRS.Chapter14.OSRBTree.osRank_eq_card_lt

-- §17.2 How to augment a data structure
open CLRS.Chapter14 in
example {α β : Type} [Inhabited β] (aug : Augmentation α β)
    (lt : α → α → Bool) (x : α) (t : AugmentedRBTree α β) :
    AugmentedRBTree.WellAugmented aug t →
      AugmentedRBTree.WellAugmented aug
        (AugmentationExecution.insert aug lt x t).tree :=
  CLRS.Chapter14.AugmentationExecution.insert_wellAugmented aug lt x t

open CLRS.Chapter14 in
example {β : Type} [Inhabited β] (aug : Augmentation ℕ β) (lt : ℕ → ℕ → Bool)
    (x : ℕ) (t : AugmentedRBTree ℕ β) :
    t.toRB.RedBlackShape →
      ∀ (combineCharge rotationCharge : ℕ),
        AugmentationExecution.maintenanceCost combineCharge rotationCharge
            (AugmentationExecution.insert aug lt x t) ≤
          combineCharge * (10 * Nat.log 2 (t.toRB.size + 1) + 1) +
            rotationCharge * (4 * Nat.log 2 (t.toRB.size + 1)) :=
  CLRS.Chapter14.AugmentationExecution.insert_maintenanceCost_log_bound aug lt x t

-- §17.1
#assert_axioms CLRS.Chapter14.OSRBTree.osRankCost_log_bound
example :
    ∀ (t : CLRS.Chapter14.OSRBTree) (x : ℕ),
      t.toRB.RedBlackShape → t.osRankCost x ≤ 2 * Nat.log 2 (t.realSize + 1) + 1 :=
  CLRS.Chapter14.OSRBTree.osRankCost_log_bound

-- §17.1
#assert_axioms CLRS.Chapter14.OSRBTree.osSelect?_eq_rankSelect?_of_wellSized
example :
    ∀ {t : CLRS.Chapter14.OSRBTree} {i : ℕ}, t.WellSized → t.osSelect? i = t.rankSelect? i :=
  CLRS.Chapter14.OSRBTree.osSelect?_eq_rankSelect?_of_wellSized

-- §17.2
#assert_axioms CLRS.Chapter14.AugmentedRBTree.wellAugmented_del
example :
    ∀ {α β : Type} [Inhabited β] (aug : CLRS.Chapter14.Augmentation α β) [Inhabited α]
      [DecidableEq α] (x : α) (lt : α → α → Bool) {t : CLRS.Chapter14.AugmentedRBTree α β},
      CLRS.Chapter14.AugmentedRBTree.WellAugmented aug t →
        CLRS.Chapter14.AugmentedRBTree.WellAugmented aug (CLRS.Chapter14.AugmentedRBTree.del aug x lt t) :=
  CLRS.Chapter14.AugmentedRBTree.wellAugmented_del

-- §17.3
#assert_axioms CLRS.Chapter14.IntervalTree.intervalSearch?_spec
example :
    ∀ {t : CLRS.Chapter14.IntervalTree},
      t.IsBST →
        t.WellAugmented →
          ∀ (q : CLRS.Chapter14.Interval),
            (t.intervalSearch? q = Option.none ↔ ¬t.hasOverlap q) ∧
              ∀ (i : CLRS.Chapter14.Interval),
                t.intervalSearch? q = Option.some i → i ∈ t.keys ∧ i.overlaps q = Bool.true :=
  CLRS.Chapter14.IntervalTree.intervalSearch?_spec

-- §17.3
example :
    ∀ (t : CLRS.Chapter14.AugmentedRBTree CLRS.Chapter14.Interval ℕ) (q : CLRS.Chapter14.Interval),
      t.toRB_low.RedBlackShape → t.toIntervalTree.intervalSearchCost q ≤ 2 * Nat.log 2 (t.toRB_low.size + 1) + 1 :=
  CLRS.Chapter14.intervalSearchCost_log_bound

-- §17.2
#assert_axioms CLRS.Chapter14.AugmentationExecution.delete_refines
example :
    ∀ {α β : Type} [Inhabited β] (aug : CLRS.Chapter14.Augmentation α β) [Inhabited α]
      [DecidableEq α] (x : α) (lt : α → α → Bool) {t : CLRS.Chapter14.AugmentedRBTree α β},
      CLRS.Chapter14.AugmentedRBTree.WellAugmented aug t →
        (CLRS.Chapter14.AugmentationExecution.delete aug x lt t).tree =
          CLRS.Chapter14.AugmentedRBTree.delete aug x lt t :=
  CLRS.Chapter14.AugmentationExecution.delete_refines

-- §17.2
#assert_axioms CLRS.Chapter14.AugmentationExecution.delete_maintenanceCost_log_bound
example :
    ∀ {β : Type} [Inhabited β] (aug : CLRS.Chapter14.Augmentation ℕ β) (x : ℕ) (lt : ℕ → ℕ → Bool)
      (t : CLRS.Chapter14.AugmentedRBTree ℕ β),
      t.toRB.RedBlackShape →
        ∀ (combineCharge rotationCharge : ℕ),
          CLRS.Chapter14.AugmentationExecution.maintenanceCost combineCharge rotationCharge
              (CLRS.Chapter14.AugmentationExecution.delete aug x lt t) ≤
            combineCharge * (18 * Nat.log 2 (t.toRB.size + 1)) +
              rotationCharge * (6 * Nat.log 2 (t.toRB.size + 1)) :=
  CLRS.Chapter14.AugmentationExecution.delete_maintenanceCost_log_bound
