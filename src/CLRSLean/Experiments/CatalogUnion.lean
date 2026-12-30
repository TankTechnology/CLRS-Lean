import CLRSLean.FourthEdition.Chapter_19.Section_19_2_Linked_List_Representation.WeightedExecution
import CLRSLean.FourthEdition.Chapter_19.Section_19_4_Analysis.ForestOutputs

/-!
# Disjoint-set replies at the point of observation

The final partition can certify a union trace even when an earlier FIND
reply was wrong. Compare each reply with the abstract partition of the
preceding prefix, before a later UNION can change the queried class.
-/

namespace CLRS.Chapter21.Analysis.Costed.Observed

variable {n : Nat}

/-- Reading replies leaves the final forest related to the abstract partition. -/
theorem execute_refines_spec (ops : List (Operation n)) (a b : Nat) :
    (Forest.partition (execute (Machine.initial n) ops).result.state.forest).sameSet a b ↔
      (runSpec (Partition.discrete : Partition Nat) (ops.map Operation.toSpec)).sameSet a b := by
  rw [execute_erase]
  exact run_refines_spec ops a b

/-- The forest FIND reply belongs to the query's class in the prefix specification. -/
theorem find_reply_spec (pre post : List (Operation n)) (x : Fin n) :
    ∃ y, (execute (Machine.initial n) (pre ++ .find x :: post)).outputs[pre.length]? =
      some (some y) ∧
      (runSpec (Partition.discrete : Partition Nat) (pre.map Operation.toSpec)).sameSet x y := by
  obtain ⟨reply, member⟩ := find_output (Machine.initial n) pre post x
  exact ⟨_, reply, (run_refines_spec pre _ _).mp member⟩

end CLRS.Chapter21.Analysis.Costed.Observed

namespace CLRS.Chapter21.LinkedList.WeightedExecution

variable {n : Nat}

/-- Read a weighted-list FIND from the whole trace and certify it against the prefix. -/
theorem find_reply_spec (s : State n) (hs : s.HeadInvariant)
    (pre post : List (Operation (Fin n))) (x : Fin n) :
    ∃ y, (execute s (pre ++ .find x :: post)).outputs[pre.length]? = some (some y) ∧
      (runSpec s.partition pre).sameSet x y ∧ (execute s pre).state.head y = y := by
  refine ⟨_, execute_find_output s pre post x, ?_⟩
  rw [← execute_refines_spec]
  exact execute_find_representative s pre hs x

end CLRS.Chapter21.LinkedList.WeightedExecution
