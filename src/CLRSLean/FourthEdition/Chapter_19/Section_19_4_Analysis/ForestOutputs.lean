import CLRSLean.FourthEdition.Chapter_19.Section_19_4_Analysis.InverseAckermann

/-!
# Reading representatives from costed forest executions

Each FIND returns the representative from the same Batteries call that compresses
the path. Each UNION contributes an empty slot so replies retain their command
indices. Later unions may change the class head without changing earlier answers.
The inherited traversal counter excludes construction of the output list.
-/

namespace CLRS.Chapter21.Analysis.Costed.Observed

variable {n : Nat}

structure Reply (n : Nat) where
  next : StepResult n
  value : Option Nat

/-- Capture the second projection before advancing the forest. -/
def perform (m : Machine n) : Operation n → Reply n
  | .union x y => ⟨step m (.union x y), none⟩
  | .find x =>
    let i := m.node x
    let r := m.forest.find i
    let state : Machine n :=
      ⟨r.1, by simp [r, m.size_eq], m.budget.afterFind i⟩
    ⟨⟨state, findEdges m.forest i + 1⟩, some r.2.1.1⟩

theorem perform_erase (m : Machine n) (op : Operation n) : (perform m op).next = step m op := by
  cases op <;> rfl

structure Trace (n : Nat) where
  result : RunResult n
  outputs : List (Option Nat)

def execute (m : Machine n) : List (Operation n) → Trace n
  | [] => ⟨⟨m,0⟩, []⟩
  | op :: ops =>
    let r := perform m op
    let t := execute r.next.state ops
    ⟨⟨t.result.state, r.next.cost + t.result.cost⟩, r.value :: t.outputs⟩

/-- Erasure preserves the whole machine, including rank witnesses, and cost. -/
theorem execute_erase (m : Machine n) (ops : List (Operation n)) :
    (execute m ops).result = run m ops := by
  induction ops generalizing m <;> simp [execute, run, perform_erase, *]

theorem outputs_length (m : Machine n) (ops : List (Operation n)) :
    (execute m ops).outputs.length = ops.length := by
  induction ops generalizing m <;> simp [execute, *]

private theorem output_at (m : Machine n) (pre post : List (Operation n)) (op : Operation n) :
    (execute m (pre ++ op :: post)).outputs[pre.length]? =
      some (perform (run m pre).state op).value := by
  induction pre generalizing m with
  | nil => rfl
  | cons a pre ih => simp [execute, run, perform_erase, ih]

theorem union_output (m : Machine n) (pre post : List (Operation n)) (x y : Fin n) :
    (execute m (pre ++ .union x y :: post)).outputs[pre.length]? = some none :=
  output_at m pre post (.union x y)

/-- Lookup at a FIND position exposes the prefix root in the queried class. -/
theorem find_output (m : Machine n) (pre post : List (Operation n)) (x : Fin n) :
    let s := (run m pre).state.forest
    (execute m (pre ++ .find x :: post)).outputs[pre.length]? = some (some (s.rootD x)) ∧
    (Forest.partition s).sameSet x (s.rootD x) := by
  let t := (run m pre).state
  have h := Forest.find_returns_root t.forest (t.node x)
  have member := Forest.find_returns_representative t.forest (t.node x)
  rw [h] at member
  exact ⟨(output_at m pre post (.find x)).trans (congrArg (fun v => some (some v)) h), member⟩

/-- The original inverse-Ackermann estimate transfers without changing units. -/
theorem execute_bound (ops : List (Operation n)) :
    (execute (Machine.initial n) ops).result.cost ≤
      9 * (ops.length + n) * inverseAckermann n := by
  rw [execute_erase]
  exact Ackermann.run_cost_le_inverseAckermann n ops

end CLRS.Chapter21.Analysis.Costed.Observed
