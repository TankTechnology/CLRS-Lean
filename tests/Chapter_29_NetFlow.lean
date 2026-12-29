import CLRSLean.FourthEdition.Chapter_29.Section_29_2_Formulating_Problems_As_Linear_Programs.NetFlow
import CLRSLean.Audit.Axioms

open CLRS.Chapter29.MaximumFlowLP
#assert_axioms CLRS.Chapter29.MaximumFlowLP.optimal_iff_cut
#assert_axioms CLRS.Chapter29.MaximumFlowLP.gross_objective

private def arcs : CLRS.Chapter26.FlowNetwork Bool where
  s := false
  t := true
  c u v := if u = v then 0 else if u then 2 else 5
  hc_nonneg u v := by split_ifs <;> norm_num
  hc_self := by simp
  hs_ne_t := by decide

private def forward (u v : Bool) : ℝ := if u = false ∧ v = true then 5 else 0

private theorem feasible : IsFeasible (network arcs) forward := by
  refine ⟨fun u v => ?_, fun u v => ?_, fun u hu ht => ?_⟩
  · unfold forward
    split <;> norm_num
  · cases u <;> cases v <;> norm_num [network, arcs, forward]
  · cases u <;> simp_all [network, arcs]

example : IsOptimal (network arcs) forward := by
  apply (CLRS.Chapter29.MaximumFlowLP.optimal_iff_cut feasible).mpr
  refine ⟨{false}, by simp [arcs], by simp [arcs], ?_⟩
  have hc : ({false} : Finset Bool)ᶜ = {true} := by decide
  rw [hc]
  simp [objective, network, arcs, forward, CLRS.Chapter29.FlowNetwork.netOutflow,
    CLRS.Chapter29.FlowNetwork.outflow, CLRS.Chapter29.FlowNetwork.inflow]

private theorem bothWays : IsFeasible (network arcs) arcs.c := by
  refine ⟨arcs.hc_nonneg, fun _ _ => le_rfl, fun u hu ht => ?_⟩
  cases u <;> simp_all [network, arcs]

example :
    (net arcs arcs.c bothWays).f false true = 3 ∧ gross (net arcs arcs.c bothWays) true false = 0 := by
  norm_num [gross, net, arcs]
