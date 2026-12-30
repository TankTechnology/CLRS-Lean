import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.Operations
import CLRSLean.Experiments.Comparisons
import CLRSLean.Experiments.SpanningReplay
import CLRSLean.Experiments.JsonInput

/-! # Output and cost tests on the same executable requests -/

#assert_axioms CLRS.Experiments.Ring.correct
#assert_axioms CLRS.Experiments.Ring.erase
#assert_axioms CLRS.Experiments.Ring.cost
#assert_axioms CLRS.Experiments.Tree.lookup_correct
#assert_axioms CLRS.Experiments.Tree.lookup_cost
#assert_axioms CLRS.Experiments.Tree.erase_correct
#assert_axioms CLRS.Experiments.Tree.erase_cost
#assert_axioms CLRS.Experiments.Tree.removeAt_erase
#assert_axioms CLRS.Experiments.Lloyd.correct
#assert_axioms CLRS.Experiments.Lloyd.cost
#assert_axioms CLRS.Experiments.Lloyd.execute_spec
#assert_axioms CLRS.Experiments.heapRepair_correct
#assert_axioms CLRS.Experiments.heapRepair_cost
#assert_axioms CLRS.Experiments.selection_agrees
#assert_axioms CLRS.Chapter05.fisherYates_map_finRange_perm
#assert_axioms CLRS.Chapter05.fisherYates_uniform
#assert_axioms CLRS.Experiments.shuffle_correct
#assert_axioms CLRS.Experiments.shuffle_cost
#assert_axioms CLRS.Experiments.shuffle_uniform

namespace Experiments.Operations
open CLRS.Experiments CLRS.Chapter10 CLRS.Chapter12 CLRS.Chapter05 CLRS.KMeans

example : let q := ArrayQueue.empty 2 (fun _ => 0)
    let r := CLRS.Experiments.Ring.run q [.get, .put 2, .put 3, .get, .put 4, .get]
    r.1.1 = [.rejected, .accepted, .rejected, .value 2, .accepted, .value 4] ∧
    r.1.2.head = 0 ∧ r.1.2.tail = 0 ∧ r.2 = ⟨2,2,7⟩ := by native_decide

private def leaf (x : Nat) := BSTree.node .empty x .empty
private def t := BSTree.node (leaf 1) 2 (.node (leaf 3) 5 .empty)

example : CLRS.Experiments.Tree.lookup 2 t = (true,1) ∧
    Tree.lookup 0 .empty = (false,0) ∧ Tree.lookup 7 t = (false,4) ∧
    Tree.lookup 3 t = (true,5) ∧ Tree.lookup 5 (.node .empty 5 (leaf 5)) = (true,1) :=
  by native_decide

example : (CLRS.Experiments.Tree.erase 2 t).1 = .node (leaf 1) 3 (leaf 5) ∧
    (Tree.erase 1 t).1 = .node .empty 2 (.node (leaf 3) 5 .empty) ∧
    (Tree.erase 5 t).1 = .node (leaf 1) 2 (leaf 3) ∧ (Tree.erase 8 t).1 = t ∧
    (Tree.erase 9 .empty).2 = 0 := by native_decide

private def initial : Clustering 3 2 ℚ := ⟨fun _ => 0, ![0,2]⟩

example : let r := CLRS.Experiments.Lloyd.execute ![1,1,0] (by decide) initial 3
    r.2 = [2, 2/3, 0, 0] ∧ r.1.distances = 18 ∧ r.1.tests = 18 ∧ r.1.means = 6 ∧
    (Lloyd.execute ![1,1,0] (by decide) initial 0).2 = [2] := by native_decide

example : CLRS.Experiments.heapRepair [1,9,5,4,3,42] 5 0 = some ([9,4,5,1,3,42],3) ∧
    heapRepair [2,1] 3 0 = none ∧ heapRepair [1] 1 1 = none ∧
    heapRepair [] 0 0 = none := by native_decide

private def first (n : Nat) : ChoiceVector n := fun i => ⟨0, Nat.sub_pos_of_lt i.isLt⟩

private def last (i : Fin 3) : Fin (3 - i.val) := ⟨2 - i.val, by omega⟩

example : let r := CLRS.Experiments.shuffle 3 last
    ((List.finRange 3).map r.1).map Fin.val = [2,0,1] ∧ r.2 = 3 ∧
    (shuffle 0 (first 0)).2 = 0 := by native_decide

example : ((List.finRange 3).map (CLRS.Chapter05.fisherYates (first 3))).map Fin.val =
    [0,1,2] ∧ (List.finRange 0).map (fisherYates (first 0)) = [] := by native_decide

-- The six schedules on three positions give six distinct permutations.
private def schedule3 (a : Fin 3) (b : Fin 2) : ChoiceVector 3 :=
  fun i => match i with
    | ⟨0,_⟩ => a
    | ⟨1,_⟩ => b
    | ⟨2,_⟩ => ⟨0, by change 0 < 1; decide⟩

example : let results := (List.finRange 3).flatMap fun a =>
    (List.finRange 2).map fun b =>
      let r := shuffle 3 (schedule3 a b)
      (((List.finRange 3).map r.1).map Fin.val, r.2)
    (results.map Prod.fst).dedup.length = 6 ∧ results.all (fun x => x.2 == 3) := by
  native_decide

example : let chain := BSTree.node .empty 1 (.node .empty 2 (leaf 3))
    Tree.lookup 4 chain = (false, 6) ∧ (Tree.erase 1 chain).1 = .node .empty 2 (leaf 3) ∧
    (Tree.erase 3 chain).1 = .node .empty 1 (leaf 2) ∧ (Tree.erase 3 chain).2 ≤ 14 := by
  native_decide

example : let xs := [5,1,5,2,1,1,3]
    (List.range xs.length).all fun i =>
      (CLRS.Chapter09.MeasuredSelect.select i xs).value ==
      (CLRS.Chapter09.PositionSelect.select (Replay.schedule true) i xs).value := by native_decide

example : (JsonInput.parse "1e9999999".toUTF8).toOption.isNone ∧
    (JsonInput.parse "\"Entry.2\"".toUTF8).toOption.isSome ∧
    (JsonInput.parse "[true,false]".toUTF8).toOption.isSome ∧
    (JsonInput.parse "[[[0]]]".toUTF8 12 2).toOption.isNone := by native_decide

end Experiments.Operations
