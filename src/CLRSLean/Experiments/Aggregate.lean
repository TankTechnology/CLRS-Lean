import CLRSLean.FourthEdition.Chapter_16.Section_16_1_Amortized_Framework.Section_16_2_Stack_And_Counter

/-!
# Aggregate costs of an executable binary counter

A local allowance can bound every finite prefix, even if one increment
touches an arbitrarily long run of set bits. In the chapter's counter the
allowance is exactly two. Its sum differs from the measured flip count by
the change in the number of set bits, including any initial credit.
-/

namespace CLRS.Chapter17.Aggregate

/-- Derive a prefix bound from local inequalities. The premise is needed
only for performed steps, and both endpoint credits are retained. -/
theorem prefix_le_of_step (cost charge credit : Nat → Nat) (n : Nat)
    (step : ∀ i < n, cost i + credit (i + 1) ≤ charge i + credit i) :
    prefixCost cost n + credit n ≤ prefixCost charge n + credit 0 := by
  induction n with
  | zero => simp [prefixCost]
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    simp only [prefixCost]
    omega

/-- Prefix equality when every local allowance is accounted for exactly. -/
theorem prefix_eq_of_step (cost charge credit : Nat → Nat) (n : Nat)
    (step : ∀ i < n, cost i + credit (i + 1) = charge i + credit i) :
    prefixCost cost n + credit n = prefixCost charge n + credit 0 := by
  induction n with
  | zero => simp [prefixCost]
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    simp only [prefixCost]
    omega

/-- The measured charge for the increment that starts after exactly i steps. -/
def flipsAt (bits : List Bool) (i : Nat) : Nat :=
  bitFlipsOfIncrement (binaryCounterAfter i bits)

/-- Indexing by completed increments recovers the chapter's recursive execution. -/
theorem prefix_eq_trace (bits : List Bool) (n : Nat) :
    prefixCost (flipsAt bits) n = binaryCounterTraceFlips n bits := by
  have shift (f : Nat → Nat) (k : Nat) :
      prefixCost f (k + 1) = f 0 + prefixCost (fun i => f (i + 1)) k := by
    induction k with
    | zero => simp [prefixCost]
    | succ k ih =>
      rw [prefixCost, ih, Nat.add_assoc]
      rfl
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    rw [shift, binaryCounterTraceFlips, ← ih (binaryCounterIncrement bits)]
    rfl

theorem after_succ (bits : List Bool) (n : Nat) :
    binaryCounterAfter (n + 1) bits = binaryCounterIncrement (binaryCounterAfter n bits) := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih => exact ih (binaryCounterIncrement bits)

/-- Each increment creates exactly one set bit and clears all traversed ones. -/
theorem increment_balance (bits : List Bool) :
    bitFlipsOfIncrement bits + trueBitCount (binaryCounterIncrement bits) =
      2 + trueBitCount bits := by
  induction bits with
  | nil => rfl
  | cons b tail ih =>
    cases b <;> simp only [bitFlipsOfIncrement, trueBitCount, binaryCounterIncrement] <;> omega

/-- Recover the exact relationship between the chapter's constant charge
and its measured bit flips, even when the starting counter is nonempty. -/
theorem trace_balance (bits : List Bool) (n : Nat) :
    binaryCounterTraceFlips n bits + trueBitCount (binaryCounterAfter n bits) =
      prefixCost bitFlipsForIncrement n + trueBitCount bits := by
  rw [← prefix_eq_trace]
  apply prefix_eq_of_step (flipsAt bits) bitFlipsForIncrement
    (fun i => trueBitCount (binaryCounterAfter i bits))
  intro i _
  rw [after_succ]
  exact increment_balance _

/-- A sequence starting without credit spends at most two flips per step on average. -/
theorem prefix_flips_le (n : Nat) : prefixCost (flipsAt []) n ≤ 2 * n := by
  have balance := trace_balance [] n
  have budget := binaryCounter_totalFlips_le n
  rw [prefix_eq_trace]
  simp only [trueBitCount] at balance
  omega

end CLRS.Chapter17.Aggregate
