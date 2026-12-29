import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_16

/-! # Chapter 16 flagship trust surface -/

#check CLRS.Chapter17.multiPop_totalCost_le
#check CLRS.Chapter17.binaryCounter_trace_totalFlips_le
#check CLRS.Chapter17.trace_totalCost_le_three_mul

#assert_axioms CLRS.Chapter17.multiPop_totalCost_le
#assert_axioms CLRS.Chapter17.binaryCounter_trace_totalFlips_le
#assert_axioms CLRS.Chapter17.trace_totalCost_le_three_mul

example : CLRS.Chapter17.multiPop [1, 2, 3] 2 = [3] := by
  decide

#check CLRS.Chapter17.StackExecution.remove_refines_multiPop
#assert_axioms CLRS.Chapter17.StackExecution.remove_refines_multiPop
#check CLRS.Chapter17.StackExecution.remove_removed
#assert_axioms CLRS.Chapter17.StackExecution.remove_removed
#check CLRS.Chapter17.StackExecution.execute_conservation
#assert_axioms CLRS.Chapter17.StackExecution.execute_conservation
#check CLRS.Chapter17.StackExecution.execute_pops_le_pushes
#assert_axioms CLRS.Chapter17.StackExecution.execute_pops_le_pushes
#check CLRS.Chapter17.StackExecution.execute_work_le
#assert_axioms CLRS.Chapter17.StackExecution.execute_work_le
#check CLRS.Chapter17.StackExecution.execute_outputs_length
#assert_axioms CLRS.Chapter17.StackExecution.execute_outputs_length

open CLRS.Chapter17 in
example (ops : List TableOp) : traceCost ops { num := 0, size := 0 } ≤ 3 * (ops.length : ℚ) :=
  CLRS.Chapter17.trace_totalCost_le_three_mul ops

universe u

-- §16.1 Aggregate analysis
#assert_axioms CLRS.Chapter17.StackExecution.execute_empty_work_le
open CLRS.Chapter17 in
example {α : Type u} (ops : List (StackExecution.Command α)) :
    (StackExecution.execute [] ops).work ≤ 3 * ops.length :=
  CLRS.Chapter17.StackExecution.execute_empty_work_le ops

-- §16.2 The accounting method
#assert_axioms CLRS.Chapter17.accounting_totalCost_le_totalCharge
open CLRS.Chapter17 in
example (tr : AccountingTrace) (n initial : ℕ) :
    tr.credit 0 = Int.ofNat initial →
      (∀ i < n, tr.credit (i + 1) = accounting_balance tr i) →
        0 ≤ tr.credit n →
          Int.ofNat (prefixCost tr.actual n) ≤
            Int.ofNat (prefixCost tr.charge n) + Int.ofNat initial :=
  CLRS.Chapter17.accounting_totalCost_le_totalCharge tr n initial

-- §16.3 The potential method
#assert_axioms CLRS.Chapter17.potential_totalCost_eq_totalAmortized_sub_delta
open CLRS.Chapter17 in
example (tr : PotentialTrace) (n : ℕ) :
    prefixCostR tr.actual n =
      prefixCostR (amortizedCost tr) n -
        (tr.potential n - tr.potential 0) :=
  CLRS.Chapter17.potential_totalCost_eq_totalAmortized_sub_delta tr n

universe depthU1

-- §16.1
#assert_axioms CLRS.Chapter17.binaryCounter_trace_potential_le
example :
    ∀ (n : ℕ) (bits : List Bool),
      CLRS.Chapter17.binaryCounterTraceFlips n bits +
          CLRS.Chapter17.trueBitCount (CLRS.Chapter17.binaryCounterAfter n bits) ≤
        CLRS.Chapter17.trueBitCount bits + 2 * n :=
  CLRS.Chapter17.binaryCounter_trace_potential_le

-- §16.2
example :
    ∀ {α : Type depthU1} (s : List α) (ops : List (CLRS.Chapter17.StackExecution.Command α)),
      (CLRS.Chapter17.StackExecution.execute s ops).stack.length +
          (CLRS.Chapter17.StackExecution.execute s ops).pops =
        s.length + (CLRS.Chapter17.StackExecution.execute s ops).pushes :=
  CLRS.Chapter17.StackExecution.execute_conservation

-- §16.4
#assert_axioms CLRS.Chapter17.arrayTable_toState_insert
example :
    ∀ {α : Type u} (t : CLRS.Chapter17.ArrayTable α) (x : α),
      (t.insert x).toState = CLRS.Chapter17.dynamicTableInsert t.toState :=
  CLRS.Chapter17.arrayTable_toState_insert

-- §16.4
#assert_axioms CLRS.Chapter17.sharpDelete_loadFactor_eq_half_of_contract
example :
    ∀ (s : CLRS.Chapter17.DynamicTableState),
      2 ≤ s.num → 4 * (s.num - 1) ≤ s.size → CLRS.Chapter17.loadFactor (CLRS.Chapter17.sharpDelete s) = 1 / 2 :=
  CLRS.Chapter17.sharpDelete_loadFactor_eq_half_of_contract

-- §16.4
#assert_axioms CLRS.Chapter17.ArrayTable.execute_correct
example :
    ∀ {α : Type*} (t : CLRS.Chapter17.ArrayTable α) (ops : List (CLRS.Chapter17.ArrayTable.Command α)),
      (t.execute ops).table.toState =
          CLRS.Chapter17.execTrace (List.map CLRS.Chapter17.ArrayTable.Command.erase ops) t.toState ∧
        ↑(t.execute ops).cost =
            CLRS.Chapter17.traceCost (List.map CLRS.Chapter17.ArrayTable.Command.erase ops) t.toState ∧
          (t.execute ops).table.elements.toList = (CLRS.Chapter17.ArrayTable.model t.elements.toList ops).1 ∧
            (t.execute ops).replies = (CLRS.Chapter17.ArrayTable.model t.elements.toList ops).2 :=
  CLRS.Chapter17.ArrayTable.execute_correct

-- §16.4
#assert_axioms CLRS.Chapter17.ArrayTable.execute_bound
example :
    ∀ {α : Type*} (ops : List (CLRS.Chapter17.ArrayTable.Command α)),
      ((CLRS.Chapter17.ArrayTable.empty.execute ops).cost : ℚ) ≤ 3 * ↑ops.length :=
  CLRS.Chapter17.ArrayTable.execute_bound
