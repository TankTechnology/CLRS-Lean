import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_04

/-! # Chapter 4 flagship trust surface -/

#check CLRS.Chapter04.strassen_runtime_bigTheta
#check CLRS.Chapter04.continuous_master_case1
#check CLRS.Chapter04.akraBazzi_bigTheta
#check CLRS.Chapter04.akraBazzi_bigTheta_critical
#check CLRS.Chapter04.balancedThreeQuarter_totalCost_le
#check CLRS.Chapter04.unbalancedThirdTwoThird_totalCost
#check CLRS.Chapter04.IntegerBranchingSpec.build_totalCost_eq
#check CLRS.Chapter04.balancedIntegerTree_totalCost_eq
#check CLRS.Chapter04.unbalancedIntegerTree_totalCost_eq
#check CLRS.Chapter04.unbalancedIntegerTree_has_unequal_depth
#check CLRS.Chapter04.balancedIntegerCost_floorRecurrence

#assert_axioms CLRS.Chapter04.strassen_runtime_bigTheta
#assert_axioms CLRS.Chapter04.continuous_master_case1
#assert_axioms CLRS.Chapter04.akraBazzi_bigTheta
#assert_axioms CLRS.Chapter04.akraBazzi_bigTheta_critical
#assert_axioms CLRS.Chapter04.balancedThreeQuarter_totalCost_le
#assert_axioms CLRS.Chapter04.unbalancedThirdTwoThird_totalCost
#assert_axioms CLRS.Chapter04.IntegerBranchingSpec.build_totalCost_eq
#assert_axioms CLRS.Chapter04.balancedIntegerTree_totalCost_eq
#assert_axioms CLRS.Chapter04.unbalancedIntegerTree_totalCost_eq
#assert_axioms CLRS.Chapter04.unbalancedIntegerTree_has_unequal_depth
#assert_axioms CLRS.Chapter04.balancedIntegerCost_floorRecurrence

-- Repair #348: execution costs and recurrence hypotheses.
#assert_axioms CLRS.Chapter04.MatrixExecution.mulWithCost_correct
#assert_axioms CLRS.Chapter04.MatrixExecution.strassenWithCost_correct
#assert_axioms CLRS.Chapter04.MatrixExecution.mulWithCost_theta
#assert_axioms CLRS.Chapter04.MatrixExecution.strassenWithCost_theta
#assert_axioms CLRS.Chapter04.balancedIntegerCost_isBigTheta
#assert_axioms CLRS.Chapter04.unbalancedIntegerCost_isBigTheta
#assert_axioms CLRS.Chapter04.normalized_tail_upper_of_eventual_regularity
#assert_axioms CLRS.Chapter04.master_case3_of_eventual_regularity
#assert_axioms CLRS.Chapter04.akraBazzi_bigTheta_nonneg

#assert_axioms CLRS.Chapter04.exactPower_expansion
#assert_axioms CLRS.Chapter04.continuousWork_leaf_term

example (a : ℝ) (T f : ℕ → ℝ)
    (h : ∀ k, T (k+1) = a * T k + f (k+1)) (k : ℕ) :
    T k = a ^ k * T 0 + ∑ j ∈ Finset.range k, a ^ j * f (k-j) :=
  CLRS.Chapter04.exactPower_expansion a T f h k
