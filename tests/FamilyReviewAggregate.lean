import CLRSLean.Experiments.Aggregate
import CLRSLean.Audit.Axioms

/-! A local allowance permits a costly increment funded by the preceding bits. -/

open CLRS.Chapter17 CLRS.Chapter17.Aggregate

#assert_axioms CLRS.Chapter17.Aggregate.prefix_le_of_step
#assert_axioms CLRS.Chapter17.Aggregate.trace_balance
#assert_axioms CLRS.Chapter17.Aggregate.prefix_flips_le

example (n : Nat) : prefixCost (flipsAt []) n ≤ 2 * n := prefix_flips_le n

example : flipsAt [] 7 = 4 ∧ prefixCost (flipsAt []) 8 = 15 ∧
    prefixCost bitFlipsForIncrement 8 = 16 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [prefix_eq_trace]
  have balance := trace_balance [] 8
  have finalBits : trueBitCount (binaryCounterAfter 8 []) = 1 := by decide +kernel
  have allowance : prefixCost bitFlipsForIncrement 8 = 16 := by decide +kernel
  rw [finalBits, allowance, show trueBitCount [] = 0 by rfl] at balance
  omega

example : binaryCounterTraceFlips 1 [true, true, true] = 4 := by
  have balance := trace_balance [true, true, true] 1
  change binaryCounterTraceFlips 1 [true, true, true] + 1 = 2 + 3 at balance
  omega

example (n : Nat) (bits : List Bool) :
    prefixCost (flipsAt bits) n + trueBitCount (binaryCounterAfter n bits) ≤
      prefixCost bitFlipsForIncrement n + trueBitCount bits := by
  apply prefix_le_of_step (flipsAt bits) bitFlipsForIncrement
    (fun i => trueBitCount (binaryCounterAfter i bits))
  intro i _
  rw [after_succ]
  exact (increment_balance _).le
