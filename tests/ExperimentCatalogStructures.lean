import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.CatalogStack
import CLRSLean.Experiments.CatalogUnion
import CLRSLean.Experiments.ForestWork
import CLRSLean.FourthEdition.Chapter_06
import CLRSLean.FourthEdition.Chapter_10
import CLRSLean.FourthEdition.Chapter_11
import CLRSLean.FourthEdition.Chapter_12
import CLRSLean.FourthEdition.Chapter_13
import CLRSLean.FourthEdition.Chapter_16
import CLRSLean.FourthEdition.Chapter_18
import CLRSLean.FourthEdition.Chapter_19

/-! # Executed operations, their replies and their measured work -/

namespace ExperimentCatalog.Structures

#assert_axioms CLRS.Chapter06.QueueTrace.run_correct

example : let r := CLRS.Chapter06.QueueTrace.run ⟨[], 0⟩ [.insert 4, .insert 9, .extract]
    r.finalState.active = [4] ∧ r.upFrames = 1 ∧ r.downFrames = 1 := by decide

#assert_axioms CLRS.Chapter10.ArrayQueue.trace_correct

open CLRS.Chapter10.ArrayQueue in
example : (CLRS.Chapter10.ArrayQueue.trace step (empty 2 (fun _ => 0))
    [.put 2, .put 3, .get, .put 4, .get]).1 =
    [.accepted, .rejected, .value 2, .accepted, .value 4] := by decide

section Hash
open CLRS.Chapter11.ExternalKeys
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

#assert_axioms CLRS.Chapter11.ExternalKeys.build_lookup
#assert_axioms CLRS.Chapter11.ExternalKeys.lookup_cost

-- Two keys initially collide. The second seed separates them, but the
-- absent key 11 hashes to the same secondary slot as the stored key 1.
private def secondSeed : Seed 13 := (⟨3, by decide⟩, 0)
private def table := build [1, 5] (identitySeed 13) (fun _ => [identitySeed 13, secondSeed])

example : CLRS.Chapter11.ExternalKeys.lookup table 5 = ⟨true, 2, 2⟩ ∧
    CLRS.Chapter11.ExternalKeys.lookup table 11 = ⟨false, 2, 2⟩ := by decide +kernel
end Hash

section Binary
open CLRS.Chapter12
private def tree : BSTree := .node (.node .empty 1 .empty) 3 (.node .empty 6 .empty)

#assert_axioms CLRS.Chapter12.BSTree.search_eq_true_iff

example : CLRS.Chapter12.BSTree.search 6 tree = true ∧
    CLRS.Chapter12.BSTree.search 4 tree = false := by decide

#assert_axioms CLRS.Chapter12.BSTree.deleteViaTransplant_eq_delete

example : CLRS.Chapter12.BSTree.deleteViaTransplant 3 tree [] =
    .node (.node .empty 1 .empty) 6 .empty := by native_decide
end Binary

section RedBlack
open CLRS.Chapter13
private def one : RBTree := .node .black .empty 2 .empty
private def three : RBTree := .node .black (.node .red .empty 1 .empty) 2
    (.node .red .empty 3 .empty)

#assert_axioms CLRS.Chapter13.RBTree.insertCounted_correct

example : let r := CLRS.Chapter13.RBTree.insertCounted 3 one
    r.result.keys = [2, 3] ∧ r.cost = 4 := by decide

#assert_axioms CLRS.Chapter13.RBTree.deleteCounted_correct

example : let r := CLRS.Chapter13.RBTree.deleteCounted 2 three
    r.result.keys = [1, 3] ∧ r.cost = 5 := by decide
end RedBlack

#assert_axioms CLRS.Chapter17.StackExecution.execute_refines
#assert_axioms CLRS.Chapter17.StackExecution.execute_empty_work_le

example : let r := CLRS.Chapter17.StackExecution.execute ([] : List Nat)
              [.pop, .push 1, .push 2, .multiPop 99, .pop]
    r.stack = [] ∧ r.outputs = [[], [], [], [2, 1], []] ∧ r.work = 9 := by decide

#assert_axioms CLRS.Chapter17.ArrayTable.execute_correct
#assert_axioms CLRS.Chapter17.ArrayTable.execute_bound

example : let r := CLRS.Chapter17.ArrayTable.execute CLRS.Chapter17.ArrayTable.empty
              [.insert 8, .insert 5, .insert 3, .delete, .delete]
    r.table.elements = #[8] ∧ r.table.capacity = 2 ∧ r.copies = 4 ∧ r.cost = 9 := by decide

section BTree
open CLRS.Chapter18
private def leaf (xs : List Nat) : BTree := .node xs []
private def sample : BTree := .node [10] [leaf [2], leaf [13, 14]]

#assert_axioms CLRS.Chapter18.BTree.BinarySearch.execute_correct

example : CLRS.Chapter18.BTree.BinarySearch.execute 2 sample = ⟨true, 2, 3⟩ ∧
    CLRS.Chapter18.BTree.BinarySearch.execute 1 sample = ⟨false, 2, 2⟩ := by native_decide

#assert_axioms CLRS.Chapter18.BTree.PageIO.insertRootIO_correct

example : let r := CLRS.Chapter18.BTree.PageIO.insertRootIO 2 4 (leaf [1, 2, 3])
    r.tree.keysOf = [2, 1, 3, 4] ∧ r.counts = ⟨4, 5, 0⟩ := by native_decide

#assert_axioms CLRS.Chapter18.BTree.PageIO.deleteFused_correct

example : let r := CLRS.Chapter18.BTree.PageIO.deleteFused 2 10 sample
    r.tree.keysOf = [13, 2, 14] ∧ r.counts = ⟨5, 2, 0⟩ := by native_decide
end BTree

#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_refines_spec
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_output
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_find_representative
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.find_reply_spec
#assert_axioms CLRS.Chapter21.LinkedList.WeightedExecution.execute_singleton_charged_le

example : let r := CLRS.Chapter21.LinkedList.WeightedExecution.execute
              (CLRS.Chapter21.LinkedList.State.singleton 4) [.union 0 1, .union 2 3, .union 1 3, .find 0]
    r.outputs = [none, none, none, some 3] ∧ r.charged = 8 := by native_decide

#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.execute_erase
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.execute_refines_spec
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.find_output
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.find_reply_spec
#assert_axioms CLRS.Chapter21.Analysis.Costed.Observed.execute_bound

example : let r := CLRS.Chapter21.Analysis.Costed.Observed.execute
              (CLRS.Chapter21.Analysis.Costed.Machine.initial 4)
              [.find 0, .union 0 1, .find 0, .union 2 3, .union 1 3, .find 0]
    r.outputs = [some 0, none, some 1, none, none, some 3] ∧ r.result.cost = 15 := by native_decide

-- A later merge must leave an earlier FIND certified against its own prefix.
open CLRS.Chapter21 CLRS.Chapter21.Analysis.Costed in
example (pre post : List (Analysis.Costed.Operation 4)) (x : Fin 4) :
    ∃ y, (Observed.execute (Machine.initial 4) (pre ++ .find x :: post)).outputs[pre.length]? =
      some (some y) ∧
      (runSpec (Partition.discrete : Partition Nat)
        (pre.map Analysis.Costed.Operation.toSpec)).sameSet x y :=
  Observed.find_reply_spec pre post x

open CLRS.Chapter21 CLRS.Chapter21.LinkedList in
example (pre post : List (Operation (Fin 4))) (x : Fin 4) :
    let s := State.singleton 4
    ∃ y, (WeightedExecution.execute s (pre ++ .find x :: post)).outputs[pre.length]? =
      some (some y) ∧ (runSpec s.partition pre).sameSet x y ∧
      (WeightedExecution.execute s pre).state.head y = y :=
  WeightedExecution.find_reply_spec _ (State.singleton_headInvariant 4) pre post x

end ExperimentCatalog.Structures

open CLRS.Chapter21.Analysis.Costed

#assert_axioms CLRS.Chapter21.Analysis.Costed.Fused.compress_spec
#assert_axioms CLRS.Chapter21.Analysis.Costed.Fused.union_spec
#assert_axioms CLRS.Chapter21.Analysis.Costed.Fused.execute_spec
#assert_axioms CLRS.Chapter21.Analysis.Costed.Fused.execute_refines_spec
#assert_axioms CLRS.Chapter21.Analysis.Costed.Fused.execute_bound

-- Start with two nontrivial components. A repeated FIND must see compression.
private def compressionTest : List (Operation 4) :=
  [.union 0 1, .union 2 3, .union 0 2, .find 3, .find 3, .union 3 3]

#guard (Fused.execute (Fused.initial 0) []).cost == 0
#guard (Fused.execute (Fused.initial 1) [.union 0 0, .find 0]).cost == 4
#guard (Fused.execute (Fused.initial 4) compressionTest).outputs ==
  (Observed.execute (Machine.initial 4) compressionTest).outputs
#guard (Fused.execute (Fused.initial 4) compressionTest).cost ==
  (Observed.execute (Machine.initial 4) compressionTest).result.cost

example : let r := CLRS.Chapter21.Analysis.Costed.Fused.execute
              (Fused.initial 4)
              [.find 0, .union 0 1, .find 0, .union 2 3, .union 1 3, .find 0]
    r.outputs = [some 0, none, some 1, none, none, some 3] ∧ r.cost = 15 := by native_decide
