import CLRSLean.FourthEdition.Chapter_10

open CLRS.Chapter10

private def emptyStack : ArrayStack Nat := ⟨fun _ => 0, 0, 1⟩

-- Popping changes the live prefix. It leaves the value in the freed cell.
example : ((arrayPush 7 emptyStack).bind arrayPop).map
    (fun p => (p.1, p.2.top, p.2.store 0, p.2.store 1)) = some (7,0,7,0) := by
  rw [CLRS.Chapter10.arrayPop_arrayPush _ _ (by decide)]
  rfl

example : ((arrayPush 7 emptyStack).bind (arrayPush 8)) = none ∧
    ((arrayPush 7 emptyStack).bind arrayPop).bind (fun p => arrayPop p.2) = none :=
  ⟨rfl, rfl⟩

private def branching : List (RoseTree Nat) :=
  [.node 1 [.node 2 [.node 3 []], .node 4 []], .node 5 []]
private def repeated : List (RoseTree Nat) :=
  [.node 1 [.node 2 [], .node 1 []], .node 2 []]

example : (toLCRSForest branching).preorder = [1,2,3,4,5] ∧
    (toLCRSForest repeated).preorder = [1,2,1,2] ∧
    (toLCRSForest ([] : List (RoseTree Nat))).preorder = [] := by
  simp only [CLRS.Chapter10.toLCRSForest_preorder]
  native_decide
