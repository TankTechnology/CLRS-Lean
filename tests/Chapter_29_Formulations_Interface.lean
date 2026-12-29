import CLRSLean.Chapter_29

/-!
# Chapter 29 formulation interface test

Verifies the public textbook formulations from Section 29.2 through the
Chapter 29 guide.
-/

namespace CLRS
namespace Chapter29

#check ShortestPathLP.IsFeasible
#check ShortestPathLP.IsOptimal
#check ShortestPathLP.feasible_le_walkWeight
#check ShortestPathLP.optimal_of_attained_walk

#check FlowNetwork
#check FlowNetwork.outflow
#check FlowNetwork.inflow
#check FlowNetwork.netOutflow
#check FlowNetwork.ConservesAt
#check FlowNetwork.IsCapacityFeasible

#check MaximumFlowLP.IsFeasible
#check MaximumFlowLP.objective
#check MaximumFlowLP.IsOptimal
#check MaximumFlowLP.isFeasible_iff
#check MaximumFlowLP.isOptimal_iff

example {V : Type*} [Fintype V] (N : FlowNetwork V) (f : V → V → ℝ) :
    MaximumFlowLP.objective N f =
      FlowNetwork.outflow f N.source - FlowNetwork.inflow f N.source := rfl

#check CostedFlowNetwork
#check MinimumCostFlowLP.IsFeasible
#check MinimumCostFlowLP.objective
#check MinimumCostFlowLP.IsOptimal
#check MinimumCostFlowLP.isFeasible_iff
#check MinimumCostFlowLP.isOptimal_iff

#check Commodity
#check MulticommodityFlowLP.IsFeasible
#check MulticommodityFlowLP.aggregate
#check MulticommodityFlowLP.isFeasible_iff
#check MulticommodityFlowLP.cost
#check MulticommodityFlowLP.IsMinimumCost
#check MulticommodityFlowLP.isMinimumCost_iff

#print axioms ShortestPathLP.feasible_le_walkWeight
#print axioms ShortestPathLP.optimal_of_attained_walk
#print axioms MaximumFlowLP.isOptimal_iff
#print axioms MinimumCostFlowLP.isOptimal_iff
#print axioms MulticommodityFlowLP.isMinimumCost_iff

end Chapter29
end CLRS

namespace ShortestPotentialTest

open CLRS.Chapter24 CLRS.Chapter29.ShortestPathLP

-- The two-edge route saves three units over the direct arc.
private def network : WeightedGraph (Fin 3) where
  edges := {(0,1), (1,2), (0,2)}
  w u v := if u = 1 then -1 else if v = 1 then 2 else 4

private def d : Fin 3 → ℝ := fun i => if i = 0 then 0 else if i = 1 then 2 else 1

example : IsOptimal network 0 2 d ∧
    (toStandardLP network 0 2).IsFeasible (fullLift network 0 2 d) ∧
    (toStandardLP network 0 2).objective (fullLift network 0 2 d) = 1 := by
  have hf : IsFeasible network 0 d := by
    refine ⟨rfl, ?_⟩
    intro u v h
    simp [network] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [network, d, Fin.ext_iff]
  have hw : network.IsWalkFrom 0 2 [0, 1, 2] :=
    ⟨by simp [WeightedGraph.Adj, network], rfl, rfl⟩
  refine ⟨optimal_of_attained_walk hf _ hw ?_, (feasible_iff_toStandardLP ..).mp hf, ?_⟩
  · norm_num [WeightedGraph.walkWeight, network, d, Fin.ext_iff]
  · rw [objective_toStandardLP]; rfl

end ShortestPotentialTest
