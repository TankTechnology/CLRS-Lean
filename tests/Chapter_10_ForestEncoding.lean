import CLRSLean.FourthEdition.Chapter_10.Section_10_3_Representing_Rooted_Trees

/-! # Siblings of the root and siblings under a child remain distinct. -/
open CLRS.Chapter10

private def branching : List (RoseTree Nat) :=
  [.node 1 [.node 2 [.node 3 []], .node 4 []], .node 5 []]

example : ofLCRSForest (toLCRSForest branching) = branching :=
  ofLCRSForest_toLCRSForest _
example : (toLCRSForest branching).preorder = [1,2,3,4,5] := by
  rw [toLCRSForest_preorder]
  native_decide
example : (toLCRSForest branching).numNodes = 5 := by native_decide

example : ofLCRSForest (toLCRSForest ([] : List (RoseTree Nat))) = [] :=
  ofLCRSForest_toLCRSForest _
