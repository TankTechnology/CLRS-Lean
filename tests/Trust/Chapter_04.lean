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

-- §4.2
example :
    ∀ (R : Type u) [Ring R] (A B : (k : ℕ) → CLRS.Chapter04.SqMat R k),
      CLRS.Chapter03.isBigTheta
        (fun k => ↑(CLRS.Chapter04.MatrixExecution.strassenWithCost R k (A k) (B k)).work) fun k =>
        ((2 ^ k : ℕ) : ℝ) ^ Real.logb 2 7 :=
  CLRS.Chapter04.MatrixExecution.strassenWithCost_theta

-- §4.4
example :
    ∀ {c base : ℝ},
      0 < c →
        0 ≤ base →
          CLRS.Chapter03.isBigTheta (CLRS.Chapter04.unbalancedIntegerCost c base) fun n => ↑n * Real.log ↑n :=
  CLRS.Chapter04.unbalancedIntegerCost_isBigTheta

-- §4.6
#assert_axioms CLRS.Chapter04.allInput_bigTheta_of_powerStep
example :
    ∀ (b : ℕ) (T g : ℕ → ℝ),
      1 < b →
        CLRS.Chapter04.MonotoneAbs T →
          CLRS.Chapter04.MonotoneAbs g →
            CLRS.Chapter04.EventuallyPowerStepBound b g →
              (CLRS.Chapter03.isBigTheta (fun i => T (b ^ i)) fun i => g (b ^ i)) →
                CLRS.Chapter03.isBigTheta T g :=
  CLRS.Chapter04.allInput_bigTheta_of_powerStep

-- §4.6
#assert_axioms CLRS.Chapter04.floorDivide_allInput_masterCase2_realLogLogScale
example :
    ∀ (a b : ℕ) (f T : ℕ → ℝ),
      CLRS.Chapter04.FloorDivideRecurrence a b f T →
        1 ≤ a →
          1 < b →
            CLRS.Chapter04.MonotoneAbs T →
              0 ≤ CLRS.Chapter04.normalizedValue a b T 0 →
                ∀ {c C : ℝ},
                  0 < c →
                    0 < C →
                      (∀ (k : ℕ), c ≤ CLRS.Chapter04.normalizedForcing a b f k) →
                        (∀ (k : ℕ), CLRS.Chapter04.normalizedForcing a b f k ≤ C) →
                          CLRS.Chapter03.isBigTheta T (CLRS.Chapter04.realLogLogScale a b) :=
  CLRS.Chapter04.floorDivide_allInput_masterCase2_realLogLogScale

-- §4.7
#assert_axioms CLRS.Chapter04.akraBazziRoot_unique
example :
    ∀ {branches : List (ℕ × ℝ)},
      CLRS.Chapter04.BranchesValid branches →
        branches ≠ [] →
          ∀ {p q : ℝ},
            CLRS.Chapter04.IsAkraBazziRoot branches p → CLRS.Chapter04.IsAkraBazziRoot branches q → p = q :=
  CLRS.Chapter04.akraBazziRoot_unique

-- §4.2
#assert_axioms CLRS.Chapter04.MatrixExecution.padded_strassen_correct
example :
    ∀ {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R),
      (CLRS.Chapter04.MatrixExecution.paddedRun (CLRS.Chapter04.MatrixExecution.strassenWithCost R) A B).value =
        A * B :=
  CLRS.Chapter04.MatrixExecution.padded_strassen_correct

-- §4.2
#assert_axioms CLRS.Chapter04.MatrixExecution.padded_strassen_bounds
example :
    ∀ {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R),
      (n : ℝ) ^ Real.logb 2 7 ≤
          ↑(CLRS.Chapter04.MatrixExecution.paddedRun (CLRS.Chapter04.MatrixExecution.strassenWithCost R) A
                B).work ∧
        ↑(CLRS.Chapter04.MatrixExecution.paddedRun (CLRS.Chapter04.MatrixExecution.strassenWithCost R) A B).work ≤
          49 * (n : ℝ) ^ Real.logb 2 7 :=
  CLRS.Chapter04.MatrixExecution.padded_strassen_bounds

-- §4.1
#assert_axioms CLRS.Chapter04.MatrixExecution.padded_mul_correct
example :
    ∀ {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R),
      (CLRS.Chapter04.MatrixExecution.paddedRun (CLRS.Chapter04.MatrixExecution.mulWithCost R) A B).value = A * B :=
  CLRS.Chapter04.MatrixExecution.padded_mul_correct
