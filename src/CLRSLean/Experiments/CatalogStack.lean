import CLRSLean.FourthEdition.Chapter_16.Section_16_1_Amortized_Framework.Section_16_2_Stack_And_Counter.StackExecution

/-!
# The Chapter 16 stack as a command interpreter

Each reply contains popped cells in top-first order. A request for more cells
than are present empties the stack. The specification uses list slices and has
no counters. The refinement below handles nonempty initial stacks as well.
-/

namespace CLRS.Chapter17.StackExecution

/-- State and reply in the list model, independently of the counted traversal. -/
def interpretStep (s : List α) : Command α → List α × List α
  | .push x => (x :: s, [])
  | .pop => (s.drop 1, s.take 1)
  | .multiPop k => (s.drop k, s.take k)

/-- The final stack and all replies, including empty replies. -/
def interpret (s : List α) : List (Command α) → List α × List (List α)
  | [] => (s, [])
  | op :: ops =>
    let (t, out) := interpretStep s op
    let (u, rest) := interpret t ops
    (u, out :: rest)

/-- Erasing counters preserves both the final stack and the entire reply stream. -/
theorem execute_refines (s : List α) (ops : List (Command α)) :
    ((execute s ops).stack, (execute s ops).outputs) = interpret s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [execute, interpret, interpretStep, step, remove_stack, remove_removed,
      ← ih]

end CLRS.Chapter17.StackExecution
