import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_31

/-! # Chapter 31 flagship trust surface -/

#check CLRS.Chapter31.modularLinearEquationSolver_complete
#check CLRS.Chapter31.rsaKeyGen_spec
#check CLRS.Chapter31.strongLiars_nat_card_le

#assert_axioms CLRS.Chapter31.modularLinearEquationSolver_complete
#assert_axioms CLRS.Chapter31.rsaKeyGen_spec
#assert_axioms CLRS.Chapter31.strongLiars_nat_card_le

example : Nat.gcd 4 6 * Nat.lcm 4 6 = 4 * 6 :=
  CLRS.Chapter31.gcd_mul_lcm_eq 4 6

#check CLRS.Chapter31.euclidWithCount_spec
#check CLRS.Chapter31.rsaKeyGen_roundTrip
#check CLRS.Chapter31.MillerRabinExecution.run_spec
#check CLRS.Chapter31.MillerRabinExecution.uniform_error_le
#assert_axioms CLRS.Chapter31.euclidWithCount_spec
#assert_axioms CLRS.Chapter31.rsaKeyGen_roundTrip_mod
#assert_axioms CLRS.Chapter31.rsaKeyGen_roundTrip
#assert_axioms CLRS.Chapter31.MillerRabinExecution.trial_spec
#assert_axioms CLRS.Chapter31.MillerRabinExecution.run_spec
#assert_axioms CLRS.Chapter31.MillerRabinExecution.run_count_le
#assert_axioms CLRS.Chapter31.MillerRabinExecution.accepted_card
#assert_axioms CLRS.Chapter31.MillerRabinExecution.uniform_error_le

example (a b : Nat) :
    CLRS.Chapter31.euclidWithCount a b =
      (CLRS.Chapter31.euclid a b, CLRS.Chapter31.euclidDivisions b a) :=
  CLRS.Chapter31.euclidWithCount_spec a b

-- §31.1 Elementary number-theoretic notions
#assert_axioms CLRS.Chapter31.division_theorem
example (a b : ℕ) :
    0 < b → ∃! q, ∃! r, a = q * b + r ∧ r < b :=
  CLRS.Chapter31.division_theorem a b

-- §31.3 Modular arithmetic
#assert_axioms CLRS.Chapter31.exists_mul_inverse_mod
example {a n : ℕ} [NeZero n] :
    a.Coprime n → ∃ x, a * x ≡ 1 [MOD n] :=
  CLRS.Chapter31.exists_mul_inverse_mod

-- §31.4 Solving modular linear equations
#assert_axioms CLRS.Chapter31.modular_linear_solvable
example (a b n : ℕ) [NeZero n] :
    (∃ x, a * x ≡ b [MOD n]) ↔ a.gcd n ∣ b :=
  CLRS.Chapter31.modular_linear_solvable a b n

-- §31.5 The Chinese remainder theorem
#assert_axioms CLRS.Chapter31.chinese_remainder
example {n m a b : ℕ} :
    n.Coprime m →
      ∃ x,
        x ≡ a [MOD n] ∧
          x ≡ b [MOD m] ∧ ∀ (y : ℕ), y ≡ a [MOD n] → y ≡ b [MOD m] → x ≡ y [MOD n * m] :=
  CLRS.Chapter31.chinese_remainder

-- §31.6 Powers of an element
#assert_axioms CLRS.Chapter31.euler_theorem
example {a n : ℕ} :
    1 < n → a.Coprime n → a ^ n.totient ≡ 1 [MOD n] :=
  CLRS.Chapter31.euler_theorem

-- §31.7 The RSA public-key cryptosystem
open CLRS.Chapter31 in
example (p q e m : ℕ) :
    Nat.Prime p →
      Nat.Prime q →
        p ≠ q →
          e.Coprime ((p - 1) * (q - 1)) →
            m < p * q →
              rsaDecrypt (rsaKeyGen p q e).2.2
                  (rsaKeyGen p q e).1
                  (rsaEncrypt (rsaKeyGen p q e).2.1
                    (rsaKeyGen p q e).1 m) =
                m :=
  CLRS.Chapter31.rsaKeyGen_roundTrip p q e m

-- §31.8 Primality testing
open CLRS.Chapter31 in
example {n : ℕ} :
    1 < n →
      Odd n →
        ¬Nat.Prime n →
          ∀ (rounds : ℕ),
            MillerRabinExecution.uniformError n rounds ≤ (1 / 4) ^ rounds :=
  CLRS.Chapter31.MillerRabinExecution.uniform_error_le

-- §31.2
#assert_axioms CLRS.Chapter31.gcd_is_smallest_positive_linear_combination
example :
    ∀ (a b : ℕ), a ≠ 0 ∨ b ≠ 0 → IsLeast {z : ℤ | 0 < z ∧ ∃ x y, z = x * ↑a + y * ↑b} ↑(a.gcd b) :=
  CLRS.Chapter31.gcd_is_smallest_positive_linear_combination
