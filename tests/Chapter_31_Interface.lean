import CLRSLean.Chapter_31

namespace CLRS
namespace Chapter31

-- Section 31.1: elementary number-theoretic notions
#check IsGCD
#check nat_gcd_isGCD
#check IsGCD.eq_gcd
#check divides_refl
#check divides_zero
#check divides_trans
#check divides_mul_right
#check divides_add
#check divides_sub
#check divides_linear_combination
#check division_unique
#check division_theorem
#check coprime_iff_gcd_eq_one
#check coprime_iff_no_common_divisor
#check prime_def_gt_one
#check prime_two
#check exists_prime_ge

-- Section 31.2: greatest common divisor
#check euclid_recursion
#check gcd_zero_left
#check gcd_zero_right
#check euclid
#check euclid_eq_gcd
#check euclid_terminates
#check gcd_is_linear_combination
#check gcd_dvd_linear_combination
#check gcd_le_positive_linear_combination
#check gcd_is_smallest_positive_linear_combination
#check gcd_eq_one_iff_coprime
#check coprime_iff_one_linear_combination
#check gcd_div_gcd_coprime
#check extendedEuclid
#check extendedEuclid_spec

-- Sections 31.3-31.9: modular arithmetic through factorization
#check mod_add
#check mod_mul
#check modEq_add
#check modEq_mul
#check modEq_pow
#check exists_mul_inverse_mod
#check mul_left_cancel_mod
#check modular_linear_solvable
#check linear_congruence_shift
#check linear_congruence_all_solutions
#check chinese_remainder_two
#check chinese_remainder_unique
#check chinese_remainder
#check modularExponentiation
#check modularExponentiation_spec
#check fermat_little_theorem
#check euler_theorem
#check totient_mul_prime
#check rsa_correct
#check fermat_test
#check fermatPseudoprime
#check pseudoprime
#check pseudoprime_correct
#check rhoStep
#check rho_collision_factor
#check nontrivial_factor_of_gcd

-- Section 31.9 probabilistic analysis (birthday bound + expected O(sqrt p))
#check noCollision
#check noCollision_prob_eq
#check birthday_noCollision_le
#check birthday_collision_ge
#check birthday_collision_prob_ge_half
#check rho_expected_rounds_le_two
#check rho_expected_draws_le
#check RhoState_valid
#check pollardStep_valid
#check pollardStep_detects
#check pollardRhoLoop_terminates_on_collision

-- Sanity checks: EUCLID computes a concrete gcd, and the division theorem
-- picks out the expected quotient and remainder.
example : euclid 48 18 = 6 := by native_decide

example : Nat.gcd 48 18 = 6 := by native_decide

example (a : ℕ) : a ∣ a * 2 := divides_mul_right (divides_refl a)

example {a b : ℕ} (h : Nat.Coprime a b) : ∃ x y : ℤ, 1 = x * (a : ℤ) + y * (b : ℤ) :=
  (coprime_iff_one_linear_combination a b).mp h

end Chapter31
end CLRS

namespace CLRS.Chapter31

-- Pin the domains of the public arithmetic identities.
example (a : ℕ) : ∃! q : ℕ, ∃! r : ℕ, a = q * 1 + r ∧ r < 1 :=
  division_theorem a 1 (by decide)

example (a n : ℕ) [NeZero n] (h : Nat.Coprime a n) :
    ∃ x : ℕ, a * x ≡ 1 [MOD n] :=
  exists_mul_inverse_mod h

example : ¬ ∃ x : ℕ, 4 * x ≡ 3 [MOD 6] := by
  rw [modular_linear_solvable]
  decide

example (a b : ℕ) : ∃ x : ℕ, x ≡ a [MOD 3] ∧ x ≡ b [MOD 5] ∧
    ∀ y : ℕ, y ≡ a [MOD 3] → y ≡ b [MOD 5] → x ≡ y [MOD 3 * 5] :=
  chinese_remainder (by decide)

example (a n : ℕ) (hn : 1 < n) (h : Nat.Coprime a n) :
    a ^ Nat.totient n ≡ 1 [MOD n] :=
  euler_theorem hn h

example : ∃! r : ℕ, 17 = 3 * 5 + r ∧ r < 5 := by
  obtain ⟨q, hr, _⟩ := division_theorem 17 5 (by decide)
  have hq : q = 3 := by
    obtain ⟨r, ⟨he, hlt⟩, _⟩ := hr
    omega
  exact hq ▸ hr

example : 17 = 3 * 5 + 2 ∧ 2 < 5 ∧ ¬ 0 < 0 := by decide
example : ¬ Nat.Coprime 4 6 := by decide

example : ∃ x : ℕ, 4 * x ≡ 2 [MOD 6] :=
  (modular_linear_solvable 4 2 6).mpr (by decide)

example : Nat.gcd 4 6 ∣ 2 :=
  (modular_linear_solvable 4 2 6).mp ⟨2, by decide⟩

-- Both solutions lie in the same residue class.
example : 8 ≠ 23 ∧ 8 ≡ 23 [MOD 3 * 5] := by
  obtain ⟨x, _, _, hu⟩ := chinese_remainder (n := 3) (m := 5) (a := 2) (b := 3) (by decide)
  exact ⟨by decide, (hu 8 (by decide) (by decide)).symm.trans (hu 23 (by decide) (by decide))⟩

example : Nat.Coprime 5 1 ∧ ¬ 1 < 1 := by decide

end CLRS.Chapter31
