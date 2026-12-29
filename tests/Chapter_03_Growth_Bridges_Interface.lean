import CLRSLean.FourthEdition.Chapter_03.Section_03_2_Standard_Functions

#check CLRS.Chapter03.isLittleO_rpow_const_exp
#check CLRS.Chapter03.isLittleO_log_rpow_rpow
#check CLRS.Chapter03.PolynomiallyBounded
#check CLRS.Chapter03.PolylogarithmicallyBounded
#check CLRS.Chapter03.polynomial_isEquivalent_leadingTerm
#check CLRS.Chapter03.polynomial_isBigTheta_degree
#check CLRS.Chapter03.nPowLog
#check CLRS.Chapter03.nPowLog_eq_rpow_log
#check CLRS.Chapter03.isLittleO_rpow_rpow
#check CLRS.Chapter03.isLittleO_rpow_nPowLog
#check CLRS.Chapter03.isLittleO_nPowLog_const_exp
#check CLRS.Chapter03.complete_growth_hierarchy

open CLRS.Chapter03

-- The hierarchy includes fractional exponents and a discrete factorial bound.
example :
    isLittleO (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) (fun n => (n : ℝ)) ∧
    isLittleO (fun n : ℕ => (2 : ℝ) ^ n) (fun n => (Nat.factorial n : ℝ)) := by
  obtain ⟨_, _, _, _, powers, _, _, factorial, _⟩ := complete_growth_hierarchy
  exact ⟨by simpa using powers (show (1 / 2 : ℝ) < 1 by norm_num), factorial⟩
