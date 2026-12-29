import CLRSLean.FourthEdition.Chapter_04

open CLRS.Chapter04 CLRS.Chapter04.MatrixExecution

example : CLRS.Chapter03.isBigTheta
    (fun k => ((strassenWithCost Int k 0 0).work : ℝ))
    (fun k => ((2 ^ k : Nat) : ℝ) ^ Real.logb 2 7) :=
  CLRS.Chapter04.MatrixExecution.strassenWithCost_theta Int (fun _ => 0) (fun _ => 0)

example : (strassenWithCost Int 0 0 0).work = 1 ∧ (strassenWithCost Int 1 0 0).work = 25 ∧
    (strassenWithCost Int 2 0 0).work = 247 := by
  simp only [strassenWithCost_work]
  decide

-- A zero base charge is allowed, whereas a zero internal toll fails positivity.
example : CLRS.Chapter03.isBigTheta (unbalancedIntegerCost 1 0)
    (fun n : ℕ => (n : ℝ) * Real.log n) ∧
    unbalancedIntegerCost 1 0 2 = 0 ∧ unbalancedIntegerCost 1 0 4 = 7 := by
  refine ⟨CLRS.Chapter04.unbalancedIntegerCost_isBigTheta (by norm_num) le_rfl,
    unbalancedIntegerCost_base le_rfl, ?_⟩
  have h : unbalancedIntegerCost 1 0 3 = 3 := by
    rw [unbalancedIntegerCost_step (by norm_num : 2 < 3)]
    norm_num [twoThirdsCeil, Nat.ceilDiv_eq_add_pred_div, unbalancedIntegerCost_base]
  rw [unbalancedIntegerCost_step (by norm_num : 2 < 4)]
  norm_num [twoThirdsCeil, Nat.ceilDiv_eq_add_pred_div, unbalancedIntegerCost_base, h]

example : ¬ (0 : ℝ) < 0 := lt_irrefl _

-- Agreement at dyadic sizes suffices for an arbitrary monotone cost.
example (T : Nat → ℝ) (hm : MonotoneAbs T) (h : ∀ i : Nat, T (2^i) = ↑(2^i : Nat)) :
    CLRS.Chapter03.isBigTheta T (fun n => (n : ℝ)) := by
  refine CLRS.Chapter04.allInput_bigTheta_of_powerStep 2 _ _ (by decide) hm
    (monotoneAbs_natCast (T := id) monotone_id) ?_ ?_
  · refine ⟨2, by norm_num, 0, ?_⟩
    intro n _
    simp [abs_mul]
  · simp_rw [h]
    exact CLRS.Chapter03.isBigTheta_refl _

-- A cost supported on powers of two has arbitrarily large zeroes.
private noncomputable def dyadicCost (n : Nat) : ℝ :=
  if 2 ^ Nat.log 2 n = n then n else 0

private theorem dyadicCost_zero {n : Nat} (h : ∀ i : Nat, 2 ^ i ≠ n) :
    dyadicCost n = 0 := if_neg (h _)

private theorem dyadicCost_odd (k : Nat) : dyadicCost (2 * k + 3) = 0 := by
  apply dyadicCost_zero
  intro i
  cases i with
  | zero => simp
  | succ i => rw [pow_succ]; omega

example : (∀ i : Nat, dyadicCost (2^i) = ↑(2^i : Nat)) ∧
    (∀ n : Nat, (∀ i : Nat, 2^i ≠ n) → dyadicCost n = 0) ∧
    ¬ MonotoneAbs dyadicCost ∧
    ¬ CLRS.Chapter03.isBigTheta dyadicCost (fun n => (n : ℝ)) := by
  refine ⟨fun i => ?_, fun _ => dyadicCost_zero, ?_, ?_⟩
  · simp [dyadicCost, Nat.log_pow (by decide : 1 < 2)]
  · intro hm
    have h := hm (by decide : 2 ≤ 3)
    rw [show dyadicCost 3 = 0 from dyadicCost_odd 0,
      show dyadicCost 2 = 2 from if_pos (by decide)] at h
    norm_num at h
  · intro h
    obtain ⟨c,hc,k,hk⟩ := (CLRS.Chapter03.isBigOmega_iff _ _).mp h.2
    have hn := hk (2*k+3) (by omega)
    rw [dyadicCost_odd, abs_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hn
    exact (not_lt_of_ge hn) (by positivity)

private def width (n : Nat) : Nat := if n = 0 then 0 else Nat.log 2 n + 1
private noncomputable def toll (n : Nat) : ℝ := if n = 0 then 0 else 1

example : CLRS.Chapter03.isBigTheta (fun n => (width n : ℝ)) (realLogLogScale 1 2) := by
  have recurrence : FloorDivideRecurrence 1 2 toll (fun n => (width n : ℝ)) := by
    constructor
    intro n
    by_cases h : 2 ≤ n
    · have hpos : n ≠ 0 := by omega
      have hdiv : n / 2 ≠ 0 := by omega
      simp only [width, toll, if_neg hpos, if_neg hdiv,
        Nat.log_of_one_lt_of_le (by decide : 1 < 2) h]
      push_cast
      ring
    · interval_cases n <;> norm_num [width, toll]
  have hm : Monotone width := by
    intro i j hij
    by_cases h : i = 0
    · simp [width, h]
    · simp [width, h, show j ≠ 0 by omega, Nat.log_mono_right hij]
  have hterm (i : Nat) : normalizedForcing 1 2 toll i = 1 := by
    simp [normalizedForcing, toll]
  exact CLRS.Chapter04.floorDivide_allInput_masterCase2_realLogLogScale 1 2 toll _ recurrence
    le_rfl (by decide) (monotoneAbs_natCast hm) (by simp [normalizedValue])
    one_pos one_pos (fun i => (hterm i).ge) (fun i => (hterm i).le)

example : width 7 = 3 ∧ width 8 = 4 := by decide

example (p : ℝ) (hp : IsAkraBazziRoot [(1,3), (1,3/2)] p) : p = 1 := by
  apply CLRS.Chapter04.akraBazziRoot_unique _ (by decide) hp akraBazziRoot_two_thirds_one
  intro ab hab
  simp at hab
  rcases hab with rfl | rfl <;> norm_num [BranchValid]

example : BranchesValid [] ∧ ¬ (([] : List (Nat × ℝ)) ≠ []) := ⟨by simp [BranchesValid], by simp⟩
