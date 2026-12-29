import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_10

open CLRS.Chapter10

#assert_axioms ArrayStack.trace_correct
#assert_axioms ArrayStack.trace_congr

open CLRS.Chapter10.ArrayQueue (Request Reply trace)

private def ops : List (Request Nat) :=
  [.get, .put 7, .put 8, .put 9, .get, .put 10, .get, .get, .get]

private def start := ArrayStack.empty 2 (fun _ => 0)

example : let out := trace ArrayStack.step start ops
          out.1 = [.rejected,.accepted,.accepted,.rejected,.value 8,
            .accepted,.value 10,.value 7,.rejected] ∧
          out.2.top = 0 ∧ out.2.store 1 = 10 := by decide

example (n : Nat) : let out := trace ArrayStack.step start (ops.take n)
                    out.2.Valid ∧ out.2.capacity = 2 ∧
                    (out.1,out.2.contents) = trace (ArrayStack.listStep 2) [] (ops.take n) :=
  ArrayStack.trace_correct (ArrayStack.empty_valid _ _) _

example :
    let out := trace ArrayStack.step (ArrayStack.empty 0 (fun _ => 4))
      [.put 5, .get, .put 6]
    out.1 = [.rejected,.rejected,.rejected] ∧ out.2.contents = [] := by decide

private def left : ArrayStack Nat := ⟨fun _ => 7, 1, 2⟩
private def right : ArrayStack Nat := ⟨fun i => if i = 0 then 7 else 42, 1, 2⟩

example (more : List (Request Nat)) :
    let a := trace ArrayStack.step left more
    let b := trace ArrayStack.step right more
    (a.1,a.2.contents) = (b.1,b.2.contents) := by
  refine ArrayStack.trace_congr (s := left) (t := right) (Nat.le_succ 1) (Nat.le_succ 1) rfl rfl ?_ more
  intro i hi
  have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  subst i
  rfl
