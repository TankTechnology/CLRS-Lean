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

universe u

-- §4.1 Multiplying square matrices
open CLRS.Chapter04 in
example (R : Type u) [Ring R] (k : ℕ) (A B : SqMat R k) :
    (MatrixExecution.mulWithCost R k A B).value = A * B ∧
      ↑(MatrixExecution.mulWithCost R k A B).work =
        mulWork (2 ^ k) :=
  CLRS.Chapter04.MatrixExecution.mulWithCost_correct R k A B

-- §4.2 Strassen’s algorithm for matrix multiplication
open CLRS.Chapter04 in
example (R : Type u) [Ring R] (k : ℕ) (A B : SqMat R k) :
    (MatrixExecution.strassenWithCost R k A B).value = A * B ∧
      strassenWork (2 ^ k) ≤
          ↑(MatrixExecution.strassenWithCost R k A B).work ∧
        ↑(MatrixExecution.strassenWithCost R k A B).work ≤
          5 * strassenWork (2 ^ k) :=
  CLRS.Chapter04.MatrixExecution.strassenWithCost_correct R k A B

-- §4.3 The substitution method for solving recurrences
#assert_axioms CLRS.Chapter04.substitution_sandwich
open CLRS.Chapter04 in
example (T L U : ℕ → ℝ) :
    L 0 ≤ T 0 →
      T 0 ≤ U 0 →
        (∀ (n : ℕ), L n ≤ T n → L (n + 1) ≤ T (n + 1)) →
          (∀ (n : ℕ), T n ≤ U n → T (n + 1) ≤ U (n + 1)) →
            IsLowerBound T L ∧ IsUpperBound T U :=
  CLRS.Chapter04.substitution_sandwich T L U

-- §4.4 The recursion-tree method for solving recurrences
open CLRS.Chapter04 in
example {c base : ℝ} {T : ℕ → ℝ} :
    UnbalancedIntegerRecurrence c base T →
      ∀ (n : ℕ), ((unbalancedIntegerSpec c base).build n).totalCost = T n :=
  CLRS.Chapter04.unbalancedIntegerTree_totalCost_eq

-- §4.5 The master method for solving recurrences
open CLRS.Chapter04 in
example (a b : ℕ) (f T : ℕ → ℝ) :
    ExactPowerRecurrence a b f T →
      ∀ (i₀ : ℕ) {c : ℝ},
        c < 1 →
          0 ≤ T 1 →
            0 < f (b ^ i₀) →
              (∀ (i : ℕ), 0 ≤ f (b ^ i)) →
                (∀ (i : ℕ), i₀ ≤ i → ↑a * f (b ^ i) ≤ c * f (b ^ (i + 1))) →
                  CLRS.Chapter03.isBigTheta (fun i => T (b ^ i)) fun i => f (b ^ i) :=
  CLRS.Chapter04.master_case3_of_eventual_regularity a b f T

-- §4.7 Akra–Bazzi recurrences
open CLRS.Chapter04 in
example {branches : List (ℕ × ℝ)} {g T : ℕ → ℝ} {n₀ : ℕ} {p q : ℝ} :
    BranchesValid branches →
      branches ≠ [] →
        IsAkraBazziRoot branches p →
          0 ≤ p →
            0 ≤ q →
              PolynomialGrowth g q →
                SatisfiesAkraBazzi branches g T n₀ →
                  CLRS.Chapter03.isBigTheta T (akraBazziScale p g) :=
  CLRS.Chapter04.akraBazzi_bigTheta_nonneg
