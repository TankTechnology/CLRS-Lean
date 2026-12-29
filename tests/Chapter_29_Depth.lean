import CLRSLean.FourthEdition.Chapter_29

open CLRS.Chapter29 Matrix

-- The lower bound -x ≤ -1 makes the initial slack basis infeasible.
private noncomputable def stripLP : StandardLP 2 1 :=
  ⟨!![1; -1], ![3, -1], 1⟩

private theorem atThree : stripLP.IsFeasible (fun _ => 3) := by
  constructor
  · intro j; norm_num
  intro i
  fin_cases i <;> norm_num [stripLP, mulVec, dotProduct, Fin.sum_univ_one]

private theorem stripCap (x) (hx : stripLP.IsFeasible x) : stripLP.objective x ≤ 3 := by
  simpa [StandardLP.objective, stripLP, mulVec, dotProduct, Fin.sum_univ_one] using hx.2 0

example : ¬ stripLP.IsFeasible 0 ∧
    ∃ x y, stripLP.IsOptimal x ∧ stripLP.IsDualOptimal y ∧
      stripLP.objective x = 3 ∧ stripLP.dualObjective y = 3 := by
  constructor
  · intro h
    have bad := h.2 1
    norm_num [stripLP] at bad
  have hb : ¬ stripLP.IsUnbounded := by
    intro h
    obtain ⟨x, hx, hgt⟩ := h 3
    exact hgt.not_ge (stripCap x hx)
  obtain ⟨x, y, hx, hy, he⟩ := CLRS.Chapter29.StandardLP.strongDuality stripLP ⟨_, atThree⟩ hb
  have h3 := hx.2 _ atThree
  rw [show stripLP.objective (fun _ => 3) = 3 by
    norm_num [stripLP, StandardLP.objective, dotProduct, Fin.sum_univ_one]] at h3
  have hx3 := (stripCap x hx.1).antisymm h3
  exact ⟨x, y, hx, hy, hx3, he.symm.trans hx3⟩

private def capLP : StandardLP 1 1 := ⟨1, fun _ => 3, 1⟩

example :
    capLP.objective 1 ≤ capLP.dualObjective (fun _ => 2) ∧
    capLP.objective 1 < capLP.dualObjective (fun _ => 2) ∧
    capLP.objective (fun _ => 3) = capLP.dualObjective 1 := by
  refine ⟨CLRS.Chapter29.StandardLP.weak_duality capLP ?_ ?_, ?_⟩
  · norm_num [capLP, IsNonnegative, StandardLP.IsFeasible]
  · norm_num [capLP, IsNonnegative, StandardLP.IsDualFeasible]
  · norm_num [capLP, StandardLP.objective, StandardLP.dualObjective, dotProduct, Fin.sum_univ_one]

example :
    let D := capLP.initialDictionary
    let T := D.pivot 0 0 (by change (1 : ℝ) ≠ 0; norm_num)
    0 < D.c 0 ∧ capLP.IsDualFeasible T.dualCertificate ∧ T.dualCertificate 0 = 1 := by
  dsimp only
  have hp : capLP.initialDictionary.a 0 0 ≠ 0 := by
    change (1 : ℝ) ≠ 0
    norm_num
  let T := capLP.initialDictionary.pivot 0 0 hp
  have hminus : T.c 0 = -1 := by
    unfold T
    rw [Dictionary.pivot_c_entering]
    norm_num [capLP, StandardLP.initialDictionary]
  have hnon : ∀ j, T.c j ≤ 0 := by
    intro j
    rw [Subsingleton.elim j 0, hminus]
    norm_num
  have hdual := CLRS.Chapter29.Dictionary.dualCertificate_isDualFeasible capLP T
    (Dictionary.pivot_equivalent _ _ _ hp) hnon
  refine ⟨by change (0 : ℝ) < 1; norm_num, hdual, ?_⟩
  have hlabel : T.nonbasicVar 0 = .inr 0 := by simp [T]
  change -T.objectiveCoeff (.inr 0) = 1
  rw [← hlabel, Dictionary.objectiveCoeff_nonbasicVar, hminus, neg_neg]

-- One nonnegative variable, with x ≤ b or x ≥ b according to the relation.
private noncomputable abbrev lineLP (rel : ConstraintRel) (b : ℝ) : GeneralLP :=
  ⟨1, 1, true, 1, fun _ => rel, 1, fun _ => b, fun _ => false⟩

example : ∃ x, (lineLP .le 3).IsOptimal x := by
  rcases CLRS.Chapter29.GeneralLP.solve_complete (lineLP .le 3) with h | h | h
  · exact (h ⟨0, by
      constructor
      · intro j _; simp
      · intro i; change ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 0) i ≤ 3; norm_num⟩).elim
  · exact h
  · obtain ⟨x, hx, hgt⟩ := h 3
    have hle := hx.2 0
    simp [lineLP, GeneralLP.objectiveSign, GeneralLP.objective, dotProduct] at hle hgt
    exact (hgt.not_ge hle).elim

example : (lineLP .ge 0).IsUnbounded := by
  rcases CLRS.Chapter29.GeneralLP.solve_complete (lineLP .ge 0) with h | ⟨x,hx⟩ | h
  · exact (h ⟨0, by
      constructor
      · intro j _; simp
      · intro i; change 0 ≤ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ 0) i; norm_num⟩).elim
  · have hx0 := hx.1.1 0 (by decide)
    have hmax := hx.2 (fun _ => x 0 + 1)
      (by constructor <;> intros <;> norm_num [lineLP] <;> linarith)
    simp [GeneralLP.objectiveSign, GeneralLP.objective, lineLP, dotProduct] at hmax
    exfalso; linarith
  · exact h

example : ¬ ∃ x, (lineLP .le (-1)).IsFeasible x := by
  have bad (x) (hx : (lineLP .le (-1)).IsFeasible x) : False := by
    have hx0 := hx.1 0 (by decide)
    have hx1 := hx.2 0
    simp [lineLP] at hx1
    linarith
  rcases CLRS.Chapter29.GeneralLP.solve_complete (lineLP .le (-1)) with h | ⟨x,hx⟩ | h
  · exact h
  · exact (bad x hx.1).elim
  · obtain ⟨x,hx,_⟩ := h 0
    exact (bad x hx).elim
