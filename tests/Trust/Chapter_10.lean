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

universe u

-- §10.2 Linked lists
open CLRS.Chapter10 in
example {α : Type u} (p : α → Bool) (xs : List α) (x : α) :
    listSearch p xs = some x ↔
      p x = true ∧
        ∃ i, ∃ (hi : i < xs.length), xs[i] = x ∧ ∀ (j : ℕ) (hj : j < i), p xs[j] = false :=
  CLRS.Chapter10.listSearch_eq_some_iff_firstIndex p xs x

#assert_axioms CLRS.Chapter10.mem_listDeleteAll_iff
open CLRS.Chapter10 in
example {α : Type u} [DecidableEq α] {x y : α} {xs : List α} :
    y ∈ listDeleteAll x xs ↔ y ∈ xs ∧ y ≠ x :=
  CLRS.Chapter10.mem_listDeleteAll_iff

-- §10.3 Representing rooted trees
#assert_axioms CLRS.Chapter10.ofLCRSForest_toLCRSForest
open CLRS.Chapter10 in
example {α : Type u} (f : List (RoseTree α)) :
    ofLCRSForest (toLCRSForest f) = f :=
  CLRS.Chapter10.ofLCRSForest_toLCRSForest f

universe depthU1

-- §10.1
example :
    ∀ {α : Type depthU1} (x : α) (s : CLRS.Chapter10.ArrayStack α),
      s.top < s.capacity →
        ((CLRS.Chapter10.arrayPush x s).bind fun s' => CLRS.Chapter10.arrayPop s') =
          Option.some
            (x, { store := CLRS.Chapter10.arrayWrite s.top x s.store, top := s.top, capacity := s.capacity }) :=
  CLRS.Chapter10.arrayPop_arrayPush

-- §10.3
#assert_axioms CLRS.Chapter10.toLCRSForest_preorder
example :
    ∀ {α : Type depthU1} (f : List (CLRS.Chapter10.RoseTree α)),
      (CLRS.Chapter10.toLCRSForest f).preorder = CLRS.Chapter10.forestPreorder f :=
  CLRS.Chapter10.toLCRSForest_preorder

-- §10.1
#assert_axioms CLRS.Chapter10.ArrayStack.trace_correct
example :
    ∀ {α : Type*} {s : CLRS.Chapter10.ArrayStack α},
      s.Valid →
        ∀ (ops : List (CLRS.Chapter10.ArrayQueue.Request α)),
          have out := CLRS.Chapter10.ArrayQueue.trace CLRS.Chapter10.ArrayStack.step s ops;
          out.2.Valid ∧
            out.2.capacity = s.capacity ∧
              (out.1, out.2.contents) =
                CLRS.Chapter10.ArrayQueue.trace (CLRS.Chapter10.ArrayStack.listStep s.capacity) s.contents ops :=
  CLRS.Chapter10.ArrayStack.trace_correct
