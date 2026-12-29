import CLRSLean.FourthEdition.Chapter_14
import CLRSLean.Audit.Axioms
#assert_axioms CLRS.Chapter15.MemoTrace.execute_correct
#assert_axioms CLRS.Chapter15.MemoTrace.cold_counts
#assert_axioms CLRS.Chapter15.MemoTrace.cold_lengths
#assert_axioms CLRS.Chapter15.MemoTrace.warm

open CLRS.Chapter15.MemoTrace

private def price (n : Nat) := [0, 1, 5, 8, 9][n]?.getD 0
private def cold := execute price 4 (fun _ => none)

-- Two cuts of length 2 beat the price of the intact rod.
example : cold.revenue = 10 ∧ cold.computed = [0,1,2,3,4] ∧ cold.hits = 6 ∧
    cold.trials = 10 := by native_decide

example : execute price 4 cold.cache = ⟨10, cold.cache, 1, [], 0⟩ :=
  warm _ _ (by native_decide)

example : (execute price 0 (fun _ => none)).computed = [0] := by native_decide

-- The precomputed length 2 is reused, and the unrelated entry 7 is preserved.
private def partialCache : Cache := fun n => if n = 2 then some 5 else if n = 7 then some 17 else none

example : (execute price 4 partialCache).computed = [0,1,3,4] ∧
    (execute price 4 partialCache).trials = 8 := by native_decide

example : (execute price 4 partialCache).cache 7 = some 17 :=
  (CLRS.Chapter15.MemoTrace.execute_correct price 4 partialCache).delta.preserve _ _ rfl

example (p : ℕ → ℕ) : (execute p 5 (fun _ => none)).trials = 15 :=
  (cold_counts p 5).2.1

example (prices : Nat → Nat) : let r := execute prices 16 (fun _ => none)
    r.computed.length = 17 ∧ r.trials = 136 ∧ r.hits = 120 := by
  obtain ⟨hc, ht, hh⟩ := CLRS.Chapter15.MemoTrace.cold_counts prices 16
  exact ⟨hc, ht, by omega⟩
