import CLRSLean.FourthEdition.Chapter_25.Section_25_3_Hungarian_Algorithm.Execution

open CLRS CLRS.Chapter26 CLRS.AssignmentProblem CLRS.AssignmentProblem.Problem
open Hungarian

namespace HungarianRegression

/-- Both rows initially prefer column 2. Giving row 0 its first choice
would force the other row to take an edge of cost 10. -/
def conflict : Problem (Fin 4) where
  G := {
    L := {0,1}
    R := {2,3}
    h_disjoint := by decide
    h_cover := by decide
    E := {(0,2),(0,3),(1,2),(1,3)}
    hE_subset := by decide }
  w := fun l r => if r = 2 then 0 else if l = 0 then 1 else 10
  h_complete := by decide
  h_eq_card := by decide

def crossed : Matching (Fin 4) conflict.G where
  edges := {(0,3),(1,2)}
  h_subset := by decide
  h_unique_left := by decide
  h_unique_right := by decide

def dual (v : Fin 4) : ℝ := if v = 3 then 1 else 0

theorem cost_one : conflict.cost conflict.hungarian.state.matching = 1 := by
  have hdual : conflict.Feasible dual := by
    intro l hl r hr
    simp [conflict] at hl hr
    rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;>
      norm_num [dual,conflict, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 2 by decide]
  have hlow := feasible_cost_lower_bound conflict hdual _ conflict.hungarian.perfect
  have hupp := conflict.hungarian_optimal.2 crossed (by unfold Matching.Perfect; decide)
  have hsum : conflict.G.L.sum dual + conflict.G.R.sum dual = 1 := by
    norm_num [conflict, dual]
    decide
  have hcross : conflict.cost crossed = 1 := by
    norm_num [cost,crossed,conflict]
    decide
  exact le_antisymm (hupp.trans_eq hcross) (hsum.symm.trans_le hlow)

example : conflict.G.L.sum conflict.hungarian.state.potential +
    conflict.G.R.sum conflict.hungarian.state.potential = 1 := by
  exact conflict.hungarian_certificate.2.2.2.symm.trans cost_one

example : (1,3) ∉ conflict.hungarian.state.matching.edges := by
  intro he
  let f := fun e : Fin 4 × Fin 4 => conflict.w e.1 e.2
  have hnonneg (e : Fin 4 × Fin 4) (_ : e ∈ conflict.hungarian.state.matching.edges) :
      0 ≤ f e := by
    simp only [f,conflict]
    split_ifs <;> norm_num
  have hl : f (1,3) ≤ conflict.cost conflict.hungarian.state.matching :=
    Finset.single_le_sum hnonneg he
  rw [cost_one] at hl
  norm_num [f,conflict,show (3 : Fin 4) ≠ 2 by decide] at hl

example : conflict.hungarian.work.augmentations = 2 ∧
    conflict.hungarian.work.shifts ≤ 4 ∧ conflict.hungarian.work.slacks ≤ 8 ∧
    conflict.hungarian.work.scans ≤ 8 ∧ conflict.hungarian.work.edits ≤ 8 := by
  have h := conflict.hungarian_work
  norm_num [show conflict.G.L.card = 2 by decide] at h
  exact h

/-- The pivot scan retains the first tied column. -/
example (a b : Entry (Fin 4)) (h : a.value = b.value) :
    scan a [b] = (a,1) := by
  simp [scan, h]

/-- The selected column is removed and the other one acquires a better parent. -/
example : update conflict (fun _ => 0) 0 0 2 [⟨2,1,0⟩,⟨3,1,10⟩] =
    ([⟨3,0,1⟩],1) := by
  change evaluate (refresh conflict (fun _ => 0) 0 0) [⟨3,1,10⟩] = _
  norm_num [evaluate, refresh, slack, conflict, show (3 : Fin 4) ≠ 2 by decide]

def empty : Problem (Fin 0) where
  G := {
    L := ∅
    R := ∅
    h_disjoint := by decide
    h_cover := by decide
    E := ∅
    hE_subset := by decide }
  w := fun _ _ => 0
  h_complete := by decide
  h_eq_card := rfl

example : empty.hungarian.state.matching.edges = ∅ := rfl
example : empty.hungarian.work = ⟨0,0,0,0,0⟩ := rfl

end HungarianRegression
