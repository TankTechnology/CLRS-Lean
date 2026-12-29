import CLRSLean.FourthEdition.Chapter_24.Section_24_6_MaxFlow_MinCut
import CLRSLean.FourthEdition.Chapter_29.Section_29_2_Formulating_Problems_As_Linear_Programs.MaximumFlow

/-!
# From nonnegative LP arcs to skew-symmetric flow

Antiparallel arcs can cancel. Taking the positive part after cancellation
preserves the value but need not reproduce both original directed amounts.
-/
noncomputable section
namespace CLRS.Chapter29.MaximumFlowLP
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Chapter26.FlowNetwork V)

def network : FlowNetwork V :=
  ⟨G.s, G.t, G.hs_ne_t, G.c, G.hc_nonneg⟩

def net (f : V → V → ℝ) (hf : IsFeasible (network G) f) : Chapter26.Flow V G where
  f u v := f u v - f v u
  hcapacity u v := (sub_le_self _ (hf.1 v u)).trans (hf.2.1 u v)
  hskew_symm u v := by ring
  hconservation u hu ht := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact (hf.2.2 u hu ht).symm

variable {G}
def gross (φ : Chapter26.Flow V G) (u v : V) : ℝ := max (φ.f u v) 0

theorem cancel (φ : Chapter26.Flow V G) (u v : V) :
    gross φ u v - gross φ v u = φ.f u v := by
  unfold gross
  rw [φ.hskew_symm v u]
  cases le_total 0 (φ.f u v) with
  | inl h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  | inr h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

theorem gross_feasible (φ : Chapter26.Flow V G) : IsFeasible (network G) (gross φ) := by
  refine ⟨fun _ _ => le_max_right _ _, fun u v => max_le (φ.hcapacity u v) (G.hc_nonneg u v), ?_⟩
  intro u hu ht
  have h := φ.hconservation u hu ht
  simp_rw [← cancel φ u] at h
  rw [sum_sub_distrib, sub_eq_zero] at h
  exact h.symm

theorem gross_objective (φ : Chapter26.Flow V G) :
    objective (network G) (gross φ) = φ.value := by
  unfold objective FlowNetwork.netOutflow FlowNetwork.outflow FlowNetwork.inflow
  rw [← sum_sub_distrib]
  simp only [cancel]
  rfl

theorem net_value {f : V → V → ℝ} (hf : IsFeasible (network G) f) :
    (net G f hf).value = objective (network G) f := by
  simp only [Chapter26.Flow.value, net, sum_sub_distrib]
  rfl

theorem optimal_iff_maximal {f : V → V → ℝ} (hf : IsFeasible (network G) f) :
    IsOptimal (network G) f ↔ (net G f hf).isMaximal := by
  constructor
  · intro h φ
    rw [net_value, ← gross_objective φ]
    exact h.2 _ (gross_feasible φ)
  · intro h
    refine ⟨hf, fun g hg => ?_⟩
    rw [← net_value hg, ← net_value hf]
    exact h _

/-- A feasible LP solution is optimal exactly when its objective attains a cut. -/
theorem optimal_iff_cut {f : V → V → ℝ} (hf : IsFeasible (network G) f) :
    IsOptimal (network G) f ↔
      ∃ S : Finset V, G.s ∈ S ∧ G.t ∉ S ∧
        objective (network G) f = ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v := by
  rw [optimal_iff_maximal hf, Chapter26.Flow.maximal_iff_exists_cut_value_eq, net_value]

end CLRS.Chapter29.MaximumFlowLP
