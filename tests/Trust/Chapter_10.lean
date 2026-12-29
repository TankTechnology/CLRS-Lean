import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_10

/-! # Chapter 10 flagship trust surface -/

#check CLRS.Chapter10.arrayPop_arrayPush
#check CLRS.Chapter10.arrayEnqueue_tail_wraps
#check CLRS.Chapter10.ofLCRS_toLCRS

#assert_axioms CLRS.Chapter10.arrayPop_arrayPush
#assert_axioms CLRS.Chapter10.arrayEnqueue_tail_wraps
#assert_axioms CLRS.Chapter10.ofLCRS_toLCRS

example :
    (CLRS.Chapter10.arrayPush 7
      ({ store := fun _ => 0, top := 0, capacity := 2 } : CLRS.Chapter10.ArrayStack Nat)).map
        (fun stack => stack.top) = some 1 := by
  decide

#assert_axioms CLRS.Chapter10.ArrayStack.empty_valid
#assert_axioms CLRS.Chapter10.ArrayQueue.empty_valid
#assert_axioms CLRS.Chapter10.arrayPush_preserves_valid
#assert_axioms CLRS.Chapter10.arrayPop_preserves_valid
#assert_axioms CLRS.Chapter10.arrayEnqueue_preserves_valid
#assert_axioms CLRS.Chapter10.arrayDequeue_preserves_valid
#assert_axioms CLRS.Chapter10.arrayEnqueue_valid_input
#assert_axioms CLRS.Chapter10.arrayDequeue_valid_input
#assert_axioms CLRS.Chapter10.listSearch_eq_none_iff
#assert_axioms CLRS.Chapter10.listSearch_eq_some_iff_firstIndex

#assert_axioms CLRS.Chapter10.ArrayQueue.trace_correct

open CLRS.Chapter10.ArrayQueue in
example {α : Type} {q : CLRS.Chapter10.ArrayQueue α} (h : q.Valid) (ops : List (Request α)) :
    let out := trace step q ops
    out.2.Valid ∧ out.2.capacity = q.capacity ∧
      (out.1, out.2.contents) = trace (listStep q.capacity) q.contents ops :=
  CLRS.Chapter10.ArrayQueue.trace_correct h ops
