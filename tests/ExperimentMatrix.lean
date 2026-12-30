import CLRSLean.Audit.Axioms
import CLRSLean.Experiments.Matrix

/-! # Matrix products, exact linear systems and singular executions -/

open CLRS.Experiments.Linear

#assert_axioms CLRS.Experiments.Linear.rows_injective
#assert_axioms CLRS.Experiments.Linear.rows_ofRows
#assert_axioms CLRS.Experiments.Linear.classical_correct
#assert_axioms CLRS.Experiments.Linear.classical_work
#assert_axioms CLRS.Experiments.Linear.strassen_correct
#assert_axioms CLRS.Experiments.Linear.strassen_work
#assert_axioms CLRS.Experiments.Linear.products_agree
#assert_axioms CLRS.Experiments.Linear.stages_exact
#assert_axioms CLRS.Experiments.Linear.factor_erase
#assert_axioms CLRS.Experiments.Linear.factor_charges
#assert_axioms CLRS.Experiments.Linear.factor_valid
#assert_axioms CLRS.Experiments.Linear.lup_correct
#assert_axioms CLRS.Experiments.Linear.lup_work
#assert_axioms CLRS.Experiments.Linear.inverse_correct
#assert_axioms CLRS.Experiments.Linear.inverse_work

private def a : Square 3 ℤ := !![1,2,0;0,1,3;4,0,1]
private def b : Square 3 ℤ := !![2,0,1;1,3,0;0,2,4]
private def product : List (List ℤ) := [[4,6,1],[1,9,12],[8,2,8]]

example : let r := CLRS.Experiments.Linear.classical a b
    rows r.value = product ∧ r.work = 112 ∧ r.copies = 41 := by native_decide

example : let r := CLRS.Experiments.Linear.strassen a b
    rows r.value = product ∧ r.work = 247 ∧ r.copies = 41 ∧
    (stages 3).map Level.charge = [72,126,49] := by native_decide

example : rows (strassen !![-2] !![3]).value = [[-6]] ∧
    (classical (n := 0) 0 0).work = 0 ∧ (strassen (n := 0) 0 0).copies = 0 := by native_decide

example : let r := CLRS.Experiments.Linear.lup !![0,1;1,0] ![4,9]
    r.output.map (fun y => List.ofFn y.2) = some [9,4] ∧ r.factorWork = 10 ∧ r.solveWork = 6 ∧
    r.pivots.map Pivot.row = [some 1,some 0] := by native_decide

example : let r := lup !![1,2;2,4] ![3,6]
    r.output.isNone ∧ r.factorWork = 8 ∧ r.solveWork = 0 ∧
    r.pivots.map Pivot.row = [some 0,none] := by native_decide

example : let r := CLRS.Experiments.Linear.inverse !![2,1;0,1]
    r.1.map rows = some [[1/2,-1/2],[0,1]] ∧ r.2 = 21 := by native_decide

example : (inverse !![1,2;2,4]).1.isNone ∧
    (inverse (n := 0) 0).1.map rows = some [] ∧ (lup (n := 0) 0 0).work = 0 := by native_decide

-- All binary 2×2 input pairs have identical decoded results, including singular inputs.
private def binary : List (Square 2 ℤ) := do
  let x ← [0,1]
  let y ← [0,1]
  let z ← [0,1]
  let w ← [0,1]
  return !![x,y;z,w]

example : binary.length = 16 ∧ binary.all (fun x => binary.all fun y =>
    rows (classical x y).value == rows (strassen x y).value) := by native_decide
