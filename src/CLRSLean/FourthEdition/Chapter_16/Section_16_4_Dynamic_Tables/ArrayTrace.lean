import CLRSLean.FourthEdition.Chapter_16.Section_16_4_Dynamic_Tables.Section_16_4_Mutable_Array_Tables

/-!
# Mixed operations on an array table

The live array implements a stack. Each command returns one optional value.
Writes and copies are accounted separately using the logical capacity of the
table, independently of any allocation decisions by Lean's runtime.
-/

namespace CLRS.Chapter17.ArrayTable

universe u
variable {α : Type u}

def empty : ArrayTable α := ⟨#[], 0, Nat.le_refl 0⟩

/-- Drop the final live entry and adjust logical capacity at quarter load. -/
def pop (t : ArrayTable α) : ArrayTable α :=
  ⟨t.elements.pop, sharpDeleteSize t.toState, by
    rw [Array.size_pop]
    exact sharpDelete_valid t.toState t.hcap⟩

theorem pop_toState (t : ArrayTable α) : t.pop.toState = sharpDelete t.toState := by
  simp [toState, pop, sharpDelete]

inductive Command (α : Type u) where
  | insert (value : α)
  | delete

def Command.erase : Command α → TableOp
  | .insert _ => .insert
  | .delete => .delete

structure Result (α : Type u) where
  table : ArrayTable α
  replies : List (Option α)
  writes : Nat
  copies : Nat

def Result.cost (r : Result α) := r.writes + r.copies

/-- Growth copies the original elements. Contraction copies the survivors. -/
def execute (t : ArrayTable α) : List (Command α) → Result α
  | [] => ⟨t, [], 0, 0⟩
  | .insert x :: ops =>
    let r := execute (t.insert x) ops
    let copies := if t.elements.size + 1 ≤ t.capacity then 0 else t.elements.size
    ⟨r.table, none :: r.replies, 1 + r.writes, copies + r.copies⟩
  | .delete :: ops =>
    let r := execute t.pop ops
    let copies := if 4 * t.pop.elements.size ≤ t.capacity then t.pop.elements.size else 0
    ⟨r.table, t.elements.back? :: r.replies, (if t.elements.size = 0 then 0 else 1) + r.writes,
      copies + r.copies⟩

/-- List semantics with exactly one reply for each command, including empty deletes. -/
def model (xs : List α) : List (Command α) → List α × List (Option α)
  | [] => (xs, [])
  | .insert x :: ops =>
    let r := model (xs ++ [x]) ops
    (r.1, none :: r.2)
  | .delete :: ops =>
    let r := model xs.dropLast ops
    (r.1, xs.getLast? :: r.2)

private theorem cost_insert (t : ArrayTable α) (x : α) (ops : List (Command α)) :
    (execute t (.insert x :: ops)).cost = t.insertCost + (execute (t.insert x) ops).cost := by
  simp only [execute, Result.cost, insertCost]
  split <;> omega

private theorem cost_delete (t : ArrayTable α) (ops : List (Command α)) :
    (execute t (.delete :: ops)).cost = sharpDeleteCost t.toState + (execute t.pop ops).cost := by
  simp only [execute, Result.cost, sharpDeleteCost, toState, pop, Array.size_pop]
  split_ifs <;> omega

theorem execute_correct (t : ArrayTable α) (ops : List (Command α)) :
    (execute t ops).table.toState = execTrace (ops.map Command.erase) t.toState ∧
    ((execute t ops).cost : ℚ) = traceCost (ops.map Command.erase) t.toState ∧
    (execute t ops).table.elements.toList = (model t.elements.toList ops).1 ∧
    (execute t ops).replies = (model t.elements.toList ops).2 := by
  induction ops generalizing t with
  | nil => simp [execute, Result.cost, model, execTrace, traceCost]
  | cons op ops ih =>
    cases op with
    | insert x =>
      obtain ⟨hs, hc, he, hr⟩ := ih (t.insert x)
      have ht : (t.insert x).elements.toList = t.elements.toList ++ [x] := by
        unfold insert
        split <;> simp
      rw [cost_insert]
      simp only [execute, model, List.map_cons, Command.erase, execTrace, traceCost, tableStep,
        tableOpCost, Nat.cast_add, arrayTable_insertCost_eq, hs, hc, he, hr, ht,
        arrayTable_toState_insert, and_self]
    | delete =>
      obtain ⟨hs, hc, he, hr⟩ := ih t.pop
      have ht : t.pop.elements.toList = t.elements.toList.dropLast := by simp [pop]
      rw [cost_delete]
      simp [execute, model, Command.erase, execTrace, traceCost, tableStep, tableOpCost,
        hs, hc, he, hr, ht, pop_toState]

theorem execute_bound (ops : List (Command α)) :
    ((execute empty ops).cost : ℚ) ≤ 3 * (ops.length : ℚ) := by
  rw [(execute_correct _ _).2.1]
  simpa [empty, toState] using trace_totalCost_le_three_mul (ops.map Command.erase)

end CLRS.Chapter17.ArrayTable
