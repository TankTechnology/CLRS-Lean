import CLRSLean.Experiments.Dictionary
import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.Updates
import CLRSLean.Experiments.UpdateWork

/-! # Equal answers and separate charges for three dictionary implementations -/

open CLRS.Experiments.Updates

#assert_axioms CLRS.Experiments.Updates.run_correct
#assert_axioms CLRS.Experiments.Updates.Chain.step_correct
#assert_axioms CLRS.Experiments.Updates.RedBlack.step_correct
#assert_axioms CLRS.Experiments.Updates.Pages.step_correct
#assert_axioms CLRS.Experiments.Updates.same_replies
#assert_axioms CLRS.Experiments.Updates.Chain.run_bound
#assert_axioms CLRS.Experiments.Updates.RedBlack.run_bound
#assert_axioms CLRS.Experiments.Updates.Pages.run_bound
#assert_axioms CLRS.Experiments.Updates.RedBlack.buildStep_spec
#assert_axioms CLRS.Experiments.Updates.RedBlack.constructor_bound
#assert_axioms CLRS.Experiments.Updates.RedBlack.constructor_log
#assert_axioms CLRS.Experiments.Updates.Pages.insertEvents_spec
#assert_axioms CLRS.Experiments.Updates.Pages.deleteEvents_spec
#assert_axioms CLRS.Experiments.Updates.Pages.action_bound

-- Force every dictionary key into the same bucket, including duplicates.
private def collision (_ : Nat) : Fin 2 := 0
private def mixed : List Command := [
  .erase 99, .insert 4, .insert 2, .insert 6, .insert 8, .insert 4, .contains 4, .erase 4,
  .contains 4, .contains 8, .erase 6, .erase 2, .contains 8, .erase 8, .contains 8]

private def answers : List (Option Bool) :=
  [none, none, none, none, none, none, some true, none, some false, some true, none, none,
    some true, none, some false]

example : let r := run (Chain.step collision) Chain.empty mixed
    r.replies = answers ∧ r.state 0 = [] ∧ r.charges.sum = 32 := by native_decide

example : let r := run RedBlack.step .empty mixed
    r.replies = answers ∧ r.state = .empty ∧ r.charges.sum = 47 := by native_decide

example : let r := run (Pages.step 2) (.node [] []) mixed
    r.replies = answers ∧ r.state.keysOf = [] ∧ r.charges.sum = 56 := by native_decide

example : let r := run RedBlack.buildStep .empty mixed
    r.replies = answers ∧ r.state = .empty ∧ r.charges.sum = 25 ∧
    r.charges = [0,2,3,3,6,3,0,3,0,0,3,2,0,0,0] := by native_decide

-- A red-red grandchild forces the three-node reconstruction. An otherwise
-- identical descent that reuses a black subtree builds just the parent.
example :
    let a := CLRS.Chapter13.RBTree.node .red .empty 1 .empty
    let b := CLRS.Chapter13.RBTree.node .red a 2 .empty
    (RedBlack.fixLeft a 3 .empty).nodes = 1 ∧
    (RedBlack.fixLeft b 3 .empty).nodes = 3 := by decide

example :
    let as := Pages.logActions 2 (.node [] []) mixed
    as.map (fun xs => (Pages.io xs).total) = (run (Pages.step 2) (.node [] []) mixed).charges ∧
    Pages.io as.flatten = ⟨38,17,1⟩ ∧ (as.flatten.map Pages.Action.repair).sum = 4 ∧
    as[4]? = some [.search 1,.splitRoot,.descend,.leaf] ∧
    as[5]? = some [.search 1] ∧ as[10]? = some [.deleteRoot 1,.merge 1,.leaf] := by
  native_decide

-- Underfull middle child. The right sibling decides whether to borrow or merge.
example :
    let t := fun ks => CLRS.Chapter18.BTree.node [2,4] [.node [1] [],.node [3] [],.node ks []]
    Pages.actions 2 (t [5,6]) (.erase 3) = [.deleteRoot 0,.borrow 2,.leaf] ∧
    Pages.actions 2 (t [5]) (.erase 3) = [.deleteRoot 0,.merge 2,.leaf] := by
  native_decide

-- Internal deletion follows the replacement key down the selected subtree.
example :
    Pages.actions 2 (.node [3] [.node [1,2] [],.node [4] []]) (.erase 3) =
      [.deleteRoot 0,.replace true 1,.leaf] ∧
    Pages.actions 2 (.node [3] [.node [1] [],.node [4,5] []]) (.erase 3) =
      [.deleteRoot 0,.replace false 1,.leaf] := by
  native_decide

-- All prefixes. This uses no assumption about the hash distribution.
example (n : Nat) (h : Nat → Fin 8) :
    (run (Chain.step h) Chain.empty (mixed.take n)).replies =
    (run (Pages.step 3) (.node [] []) (mixed.take n)).replies := by
  obtain ⟨hr, rb⟩ := same_replies h (show 2 ≤ 3 by decide) (mixed.take n)
  exact hr.trans rb

-- Distinct bucket routing, a missing colliding key and an unchanged neighbor.
private def parity (x : Nat) : Fin 2 := ⟨x % 2, Nat.mod_lt _ (by decide)⟩

example : let r := run (Chain.step parity) Chain.empty
              [.insert 2, .insert 1, .insert 4, .erase 6, .contains 2, .contains 6]
    r.state 0 = [4, 2] ∧ r.state 1 = [1] ∧ r.charges = [1, 1, 1, 3, 3, 3] := by decide

-- The logarithmic bound for updates is charged on the real pre-command size.
example (cs : List Command) :
    let r := run RedBlack.step .empty cs
    RedBlack.Represents r.state (interpret ∅ cs).1 ∧
      r.charges.sum ≤ budget RedBlack.step RedBlack.limit .empty cs := by
  have h := run_correct RedBlack.step_correct RedBlack.empty_rep cs
  exact ⟨h.1, h.2.2.2⟩

#assert_axioms CLRS.Experiments.Dictionary.compare_correct
#assert_axioms CLRS.Experiments.Dictionary.compare_bound

open CLRS.Experiments.Dictionary

example : let r := CLRS.Experiments.Dictionary.compare collision 2 mixed
    r.map Event.command = mixed ∧ r.map Event.chainReply = answers ∧
    r.map Event.treeReply = answers ∧ r.map Event.pageReply = answers ∧
    (r.map Event.chainWork).sum = 32 ∧ (r.map Event.treeWork).sum = 47 ∧
    (r.map Event.pageWork).sum = 56 := by native_decide

example : (CLRS.Experiments.Replay.dictionary.cases.map (·.frames.length)) = [15, 7] ∧
    (CLRS.Experiments.Replay.dictionary.cases.map (·.output)) =
      ["Query results in order · yes, no, yes, yes, no", "Query results in order · yes, no, yes"] := by
  native_decide
