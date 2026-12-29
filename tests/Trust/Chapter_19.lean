import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_19

/-! # Chapter 19 flagship trust surface -/

#check CLRS.Chapter21.Forest.union_refines_merge
#check CLRS.Chapter21.Analysis.Costed.run_refines_spec
#check CLRS.Chapter21.Analysis.Ackermann.run_cost_le_inverseAckermann_of_universe_le_ops

#assert_axioms CLRS.Chapter21.Forest.union_refines_merge
#assert_axioms CLRS.Chapter21.Analysis.Costed.run_refines_spec
#assert_axioms CLRS.Chapter21.Analysis.Ackermann.run_cost_le_inverseAckermann_of_universe_le_ops

example :
    (CLRS.Chapter21.Partition.discrete : CLRS.Chapter21.Partition Nat).sameSet 2 2 := by
  rfl

#check CLRS.Chapter21.LinkedList.WeightedExecution.singleton_sized
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.singleton_sized
#check CLRS.Chapter21.LinkedList.WeightedExecution.union_sized
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.union_sized
#check CLRS.Chapter21.LinkedList.WeightedExecution.union_changes_cost
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.union_changes_cost
#check CLRS.Chapter21.LinkedList.WeightedExecution.execute_rewrites_eq_sum
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_rewrites_eq_sum
#check CLRS.Chapter21.LinkedList.WeightedExecution.execute_singleton_rewrites_le
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_singleton_rewrites_le
#check CLRS.Chapter21.LinkedList.WeightedExecution.execute_singleton_charged_le
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_singleton_charged_le
#check CLRS.Chapter21.LinkedList.WeightedExecution.execute_refines_spec
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_refines_spec
#check CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_output
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_output
#check CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_representative
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_representative

open CLRS.Chapter21.Analysis in
example (n : Nat) (ops : List (Costed.Operation n)) (hnm : n ≤ ops.length) :
    (Costed.run (Costed.Machine.initial n) ops).cost ≤ 18 * ops.length * inverseAckermann n :=
  CLRS.Chapter21.Analysis.Ackermann.run_cost_le_inverseAckermann_of_universe_le_ops n ops hnm

universe u

-- §19.1 Disjoint-set operations
#assert_axioms CLRS.Chapter21.stepSpec_union_sameSet_iff
open CLRS.Chapter21 in
example {α : Type u} (P : Partition α) (x y a b : α) :
    (stepSpec P (Operation.union x y)).sameSet a b ↔
      P.sameSet a b ∨ P.sameSet a x ∧ P.sameSet y b ∨ P.sameSet a y ∧ P.sameSet x b :=
  CLRS.Chapter21.stepSpec_union_sameSet_iff P x y a b

-- §19.2 Linked-list representation of disjoint sets
open CLRS.Chapter21 in
example {n : ℕ} (ops : List (Operation (Fin n))) :
    (LinkedList.WeightedExecution.execute
          (LinkedList.State.singleton n) ops).charged ≤
      ops.length + n * n.log2 :=
  CLRS.Chapter21.LinkedList.WeightedExecution.execute_singleton_charged_le ops

-- §19.3 Disjoint-set forests
#assert_axioms CLRS.Chapter21.Forest.find_preserves_sameSet
open CLRS.Chapter21 in
example (s : Forest.State) (x : Fin (Batteries.UnionFind.size s)) (a b : ℕ) :
    (Forest.partition (Batteries.UnionFind.find s x).fst).sameSet a b ↔
      (Forest.partition s).sameSet a b :=
  CLRS.Chapter21.Forest.find_preserves_sameSet s x a b

open CLRS.Chapter21 in
example (s : Forest.State) (x y : Fin (Batteries.UnionFind.size s)) (a b : ℕ) :
    (Forest.partition (Batteries.UnionFind.union s x y)).sameSet a b ↔
      ((Forest.partition s).merge ↑x ↑y).sameSet a b :=
  CLRS.Chapter21.Forest.union_refines_merge s x y a b

-- §19.2
example :
    ∀ {n : ℕ} (s : CLRS.Chapter21.LinkedList.State n) (before suffix : List (CLRS.Chapter21.Operation (Fin n)))
      (x : Fin n),
      (CLRS.Chapter21.LinkedList.WeightedExecution.execute s
              (before ++ CLRS.Chapter21.Operation.find x :: suffix)).outputs[before.length]? =
        Option.some (Option.some ((CLRS.Chapter21.LinkedList.WeightedExecution.execute s before).state.head x)) :=
  CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_output

-- §19.2
example :
    ∀ {n : ℕ} (s : CLRS.Chapter21.LinkedList.State n) (ops : List (CLRS.Chapter21.Operation (Fin n))),
      (CLRS.Chapter21.LinkedList.WeightedExecution.execute s ops).state.partition =
        CLRS.Chapter21.runSpec s.partition ops :=
  CLRS.Chapter21.LinkedList.WeightedExecution.execute_refines_spec

-- §19.4
#assert_axioms CLRS.Chapter21.Analysis.Ackermann.run_cost_le_inverseAckermann
example :
    ∀ (n : ℕ) (ops : List (CLRS.Chapter21.Analysis.Costed.Operation n)),
      (CLRS.Chapter21.Analysis.Costed.run (CLRS.Chapter21.Analysis.Costed.Machine.initial n) ops).cost ≤
        9 * (ops.length + n) * CLRS.Chapter21.Analysis.inverseAckermann n :=
  CLRS.Chapter21.Analysis.Ackermann.run_cost_le_inverseAckermann

-- §19.4
example :
    ∀ {n : ℕ} (ops : List (CLRS.Chapter21.Analysis.Costed.Operation n)) (a b : ℕ),
      (CLRS.Chapter21.Forest.partition
              (CLRS.Chapter21.Analysis.Costed.run (CLRS.Chapter21.Analysis.Costed.Machine.initial n)
                    ops).state.forest).sameSet
          a b ↔
        (CLRS.Chapter21.runSpec CLRS.Chapter21.Partition.discrete
              (List.map CLRS.Chapter21.Analysis.Costed.Operation.toSpec ops)).sameSet
          a b :=
  CLRS.Chapter21.Analysis.Costed.run_refines_spec

-- §19.4
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.find_output
example :
    ∀ {n : ℕ} (m : CLRS.Chapter21.Analysis.Costed.Machine n)
      (pre post : List (CLRS.Chapter21.Analysis.Costed.Operation n)) (x : Fin n),
      have s := (CLRS.Chapter21.Analysis.Costed.run m pre).state.forest;
      (CLRS.Chapter21.Analysis.Costed.Observed.execute m
                (pre ++ CLRS.Chapter21.Analysis.Costed.Operation.find x :: post)).outputs[pre.length]? =
          Option.some (Option.some (s.rootD ↑x)) ∧
        (CLRS.Chapter21.Forest.partition s).sameSet (↑x) (s.rootD ↑x) :=
  CLRS.Chapter21.Analysis.Costed.Observed.find_output

-- §19.4
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.execute_bound
example :
    ∀ {n : ℕ} (ops : List (CLRS.Chapter21.Analysis.Costed.Operation n)),
      (CLRS.Chapter21.Analysis.Costed.Observed.execute (CLRS.Chapter21.Analysis.Costed.Machine.initial n)
              ops).result.cost ≤
        9 * (ops.length + n) * CLRS.Chapter21.Analysis.inverseAckermann n :=
  CLRS.Chapter21.Analysis.Costed.Observed.execute_bound
