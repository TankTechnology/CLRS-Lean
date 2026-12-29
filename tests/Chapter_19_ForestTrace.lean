import CLRSLean.FourthEdition.Chapter_19

/-! # The inverse-Ackermann result starts after singleton initialization. -/
open CLRS.Chapter21.Analysis

private def ops : List (Costed.Operation 2) :=
  [.union 0 1, .find 0, .find 1, .union 0 1]

example : (Costed.run (Costed.Machine.initial 2) []).cost = 0 := rfl
example : (Costed.run (Costed.Machine.initial 2) ops).cost = 10 := by native_decide
example : (Costed.run (Costed.Machine.initial 2) ops).cost ≤
    18 * ops.length * inverseAckermann 2 :=
  Ackermann.run_cost_le_inverseAckermann_of_universe_le_ops 2 ops (by decide)

open CLRS.Chapter21

-- A singleton union joins exactly two classes. A later operation cannot
-- split this pair, even if it compresses a path or repeats the union.
example (rest : List (Operation Nat)) :
    (runSpec Partition.discrete (.union 0 1 :: rest)).sameSet 0 1 := by
  rw [runSpec_cons]
  apply runSpec_preserves_sameSet
  exact (stepSpec_union_sameSet_iff Partition.discrete 0 1 0 1).mpr
    (.inr (.inl ⟨rfl, rfl⟩))

example (s : Forest.State) (x : Fin s.size) (a b : Nat) :
    (Forest.partition (s.find x).1).sameSet a b ↔ (Forest.partition s).sameSet a b :=
  Forest.find_preserves_sameSet s x a b

example : let p := stepSpec (Partition.discrete : Partition Nat) (.union 0 1)
    let q := stepSpec p (.union 0 1)
    p.sameSet 0 1 ∧ ¬p.sameSet 0 2 ∧ q.sameSet 0 1 ∧ ¬q.sameSet 0 2 := by
  simp [stepSpec_union_sameSet_iff, Partition.discrete_sameSet_iff]

section
attribute [-simp] Forest.singletonForest_succ

-- Build two nontrivial classes with a fifth node kept separate.
private def firstPair : Forest.State :=
  (Forest.singletonForest 5).union ⟨0, by simp⟩ ⟨1, by simp⟩

private def twoPairs : Forest.State :=
  firstPair.union ⟨2, by simp [firstPair]⟩ ⟨3, by simp [firstPair]⟩

example : let s := twoPairs.union ⟨0, by simp [twoPairs, firstPair]⟩ ⟨1, by simp [twoPairs, firstPair]⟩
    (Forest.partition s).sameSet 0 1 ∧ ¬(Forest.partition s).sameSet 0 2 := by
  simp [twoPairs, firstPair,
    Forest.union_refines_merge, Partition.merge_sameSet_iff,
    Forest.singletonForest_refines_discrete, Partition.discrete_sameSet_iff]

private def joined : Forest.State :=
  twoPairs.union ⟨1, by simp [twoPairs, firstPair]⟩ ⟨3, by simp [twoPairs, firstPair]⟩

-- Node 0 initially reaches 3 through 1. Compressing it preserves both
-- connectivity across the merge and separation from node 4.
private def zeroNode : Fin joined.size := ⟨0, by simp [joined, twoPairs, firstPair]⟩

example : joined.parent zeroNode = 1 ∧ (joined.find zeroNode).1.parent zeroNode = 3 := by
  rw [Forest.find_compresses_path]
  native_decide

example : let p := Forest.partition (joined.find zeroNode).1
    p.sameSet 0 2 ∧ ¬p.sameSet 0 4 := by
  simp [Forest.find_preserves_sameSet, joined, twoPairs, firstPair,
    Forest.union_refines_merge, Partition.merge_sameSet_iff,
    Forest.singletonForest_refines_discrete, Partition.discrete_sameSet_iff]

end
