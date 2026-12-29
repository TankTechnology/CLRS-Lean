import CLRSLean.FourthEdition.Chapter_33.Section_33_3_Gradient_Descent

open CLRS.GradientDescent Set Filter
noncomputable section
namespace FixedStep

def halfSq (z : ℝ) := if z ≤ 0 then 0 else z ^ 2 / 2

lemma sqDeriv (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
  convert! ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const (2 : ℝ) using 1
  all_goals first | rfl | ring1 | (funext z; simp only [Pi.mul_apply, pow_two])

lemma halfSqDerivative (x : ℝ) : HasDerivAt halfSq (max x 0) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy using if_pos hy.le
  · subst x
    rw [max_self]
    have hl : HasDerivWithinAt halfSq 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ self_mem_Iic
      intro y hy
      exact if_pos hy
    have hr : HasDerivWithinAt halfSq 0 (Ici 0) 0 := by
      apply (sqDeriv 0).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with h|h
      · subst y
        norm_num [halfSq]
      · exact if_neg (not_le.mpr h)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_left h.le]
    apply (sqDeriv x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy using if_neg (not_le.mpr hy)

/-- Huber loss with threshold 1. -/
def huber (x : ℝ) := halfSq (x+1) - halfSq (x-1) - x - 1/2

def clip (x : ℝ) := max (x+1) 0 - max (x-1) 0 - 1

theorem huberDerivative (x : ℝ) : HasDerivAt huber (clip x) x := by
  have h₁ := (halfSqDerivative (x+1)).comp x ((hasDerivAt_id' x).add_const 1)
  have h₂ := (halfSqDerivative (x-1)).comp x ((hasDerivAt_id' x).sub_const 1)
  unfold huber
  simpa [Function.comp_def,huber,clip] using
    (((h₁.sub h₂).sub (hasDerivAt_id' x)).sub_const (1/2 : ℝ))

theorem huberConvex : ConvexOn ℝ univ huber := by
  apply Monotone.convexOn_univ_of_deriv (fun x => (huberDerivative x).differentiableAt)
  intro x y h
  rw [(huberDerivative x).deriv, (huberDerivative y).deriv]
  unfold clip
  simp only [max_def]
  split_ifs <;> linarith

theorem huberGrad (x : ℝ) : gradient huber x = clip x := by
  rw [gradient_eq_deriv', (huberDerivative x).deriv]

theorem huberBound (x : ℝ) : ‖gradient huber x‖ ≤ 1 := by
  rw [huberGrad, Real.norm_eq_abs, abs_le]
  simp only [clip,max_def]
  split_ifs <;> constructor <;> linarith

theorem huberMin (x : ℝ) : huber 0 ≤ huber x := by
  have h := gradient_inner_le_sub (x:=0) (y:=x) huberConvex (huberDerivative 0).differentiableAt
  rw [huberGrad] at h
  norm_num [clip] at h
  linarith

theorem twoCycle (n : ℕ) :
    gdIterates 3 (-1 : ℝ) huber (2*n) = -1 ∧
    gdIterates 3 (-1 : ℝ) huber (2*n+1) = 2 := by
  have step : gradientStep 3 (-1 : ℝ) huber = 2 := by
    norm_num [gradientStep,huberGrad,clip,max_def,smul_eq_mul]
  have back : gradientStep 3 (2 : ℝ) huber = -1 := by
    norm_num [gradientStep,huberGrad,clip,max_def,smul_eq_mul]
  induction n with
  | zero => exact ⟨rfl,step⟩
  | succ n ih =>
    rw [show 2 * n.succ = 2*n+1+1 by omega]
    simp only [gdIterates, ih.1, step, back, and_self]

theorem sumEven (n : ℕ) :
    (∑ k ∈ Finset.range (2*n), gdIterates 3 (-1 : ℝ) huber k) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * n.succ = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, (twoCycle n).1, (twoCycle n).2]
    push_cast
    ring

theorem averageEven (n : ℕ) (hn : 0 < n) :
    avgIterate 3 (-1 : ℝ) huber (2*n) = 1/2 := by
  rw [avgIterate, sumEven, smul_eq_mul]
  push_cast
  field_simp

theorem gapEven (n : ℕ) (hn : 0 < n) :
    huber (avgIterate 3 (-1 : ℝ) huber (2*n)) - huber 0 = 1/8 := by
  rw [averageEven n hn]
  norm_num [huber,halfSq]

/-- The original finite-horizon guarantee holds on this example. -/
theorem finiteBound (K : ℕ) (hK : 0 < K) :
    huber (avgIterate 3 (-1 : ℝ) huber K) - huber 0 ≤
      ‖(-1 : ℝ) - 0‖ ^ 2 / (2 * 3 * K) + 3 * 1 ^ 2 / 2 :=
  avgIterate_suboptimality_le huberConvex
    (fun x => (huberDerivative x).differentiableAt) (by norm_num : (0:ℝ) < 3)
    huberBound hK

/-- The same hypotheses cannot give convergence of the objective gap to zero
at every fixed positive learning rate. -/
theorem gapNotTendstoZero :
    ¬ Tendsto (fun K : ℕ => huber (avgIterate 3 (-1 : ℝ) huber K) - huber 0)
      atTop (nhds 0) := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)))
  have hlt : huber (avgIterate 3 (-1 : ℝ) huber (2 * (N + 1))) - huber 0 < 1/8 :=
    hN (2 * (N + 1)) (by omega)
  rw [gapEven _ (by omega)] at hlt
  exact lt_irrefl _ hlt

end FixedStep

#check CLRS.GradientDescent.objectiveGap_tendsto_zero

-- For the very same objective and starting point, a horizon-specific step works.
open FixedStep in
example : Tendsto (fun K : ℕ => huber (avgIterate (1 / Real.sqrt K) (-1 : ℝ) huber K) -
    huber 0) atTop (nhds 0) :=
  objectiveGap_tendsto_zero _ huberConvex (fun y => (huberDerivative y).differentiableAt)
    huberBound huberMin
