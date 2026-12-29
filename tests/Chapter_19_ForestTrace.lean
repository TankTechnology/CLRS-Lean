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
