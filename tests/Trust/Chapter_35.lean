import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_35

/-! # Chapter 35 flagship trust surface -/

#check CLRS.ApproxVertexCover.Graph.approxVertexCover_two_approx
#check CLRS.TSP.TreeOn.tsp_two_approx
#check CLRS.ApproxSubsetSum.approxSubsetSum_fptas
#check CLRS.ApproxSubsetSum.approxSubsetSumWithCost_value
#check CLRS.ApproxSubsetSum.approxSubsetSumWithCost_work_le
#check CLRS.ApproxSubsetSum.approxSubsetSumWithCost_fptas

#assert_axioms CLRS.ApproxVertexCover.Graph.approxVertexCover_two_approx
#assert_axioms CLRS.TSP.TreeOn.tsp_two_approx
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSum_fptas
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSumWithCost_value
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSumWithCost_work_le
#assert_axioms CLRS.ApproxSubsetSum.approxSubsetSumWithCost_fptas

#assert_axioms CLRS.TSP.GraphAdapter.graphTour_two_approx
#assert_axioms CLRS.SetCover.greedySetCover_card_eq_cost
#assert_axioms CLRS.SetCover.greedySetCover_card_approx
#assert_axioms CLRS.SetCover.greedySetCover_card_ln_approx
#assert_axioms CLRS.RandomizedLP.VertexCoverLP.execute_correct

open CLRS.ApproxSubsetSum in
example {xs : List Nat} {t : Nat} {ε : Real} (hε : 0 < ε) (h1 : ε ≤ 1) (ht : 1 ≤ t) :
    let run := approxSubsetSumWithCost xs t ε
    run.value ∈ subsetSums xs ∧ run.value ≤ t ∧
      (optimalSum xs t : Real) ≤ (1 + ε) * (run.value : Real) ∧
      (run.work : Real) ≤ 48 * ((xs.length : Real) + 1) ^ 2 * (Real.log (t : Real) + 1) / ε :=
  CLRS.ApproxSubsetSum.approxSubsetSumWithCost_fptas hε h1 ht
