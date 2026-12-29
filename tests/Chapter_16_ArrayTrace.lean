import CLRSLean.FourthEdition.Chapter_16
import CLRSLean.Audit.Axioms
#assert_axioms CLRS.Chapter17.ArrayTable.execute_correct
#assert_axioms CLRS.Chapter17.ArrayTable.execute_bound

open CLRS.Chapter17.ArrayTable

private def grow : List (Command Nat) := [.insert 8, .insert 5, .insert 3]
private def shrink := grow ++ [.delete, .delete]
private def drain := shrink ++ [.delete, .delete]

example : (execute empty grow).table.capacity = 4 ∧ (execute empty grow).copies = 3 := by decide

example : (execute empty shrink).table.capacity = 2 ∧
    (execute empty shrink).table.elements = #[8] ∧ (execute empty shrink).copies = 4 := by decide

example : (execute empty drain).table.capacity = 0 ∧ (execute empty drain).cost = 10 ∧
    (execute empty drain).replies = [none, none, none, some 3, some 5, some 8, none] := by decide

example : (execute empty drain).replies = (model [] drain).2 ∧
    ((execute empty drain).cost : ℚ) ≤ 3 * (drain.length : ℚ) :=
  ⟨(CLRS.Chapter17.ArrayTable.execute_correct _ drain).2.2.2, CLRS.Chapter17.ArrayTable.execute_bound drain⟩
