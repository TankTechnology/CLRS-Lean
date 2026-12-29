import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_09

open CLRS.Chapter09

#assert_axioms MeasuredSelect.select_erase
#assert_axioms MeasuredSelect.select_comparisons_le
#assert_axioms MeasuredSelect.select_comparisons_budget
#assert_axioms MeasuredSelect.select_correct

open MeasuredSelect

example (k : Nat) (xs : List Nat) :
    (select k xs).value = recursiveMedianOfMediansSelect? k xs ∧
    (select k xs).comparisons ≤ 200 * xs.length :=
  ⟨select_erase _ _, select_comparisons_le _ _⟩

-- Cross the small-sort cutoff, then leave two keys outside the full groups.
example : select 48 (List.range 49) = ⟨some 48, 224⟩ ∧
    select 49 (List.range 50) = ⟨some 49, 226⟩ ∧
    select 51 (List.range 52) = ⟨some 51, 243⟩ ∧
    select 52 (List.range 52) = ⟨none, 243⟩ := by decide +kernel

-- Equal inputs finish in the middle block. Ten groups of five take forty
-- comparisons, their ten medians take 9 + 20, and the final scan uses 104.
example : select 17 (List.replicate 52 9) = ⟨some 9, 173⟩ ∧
    select 1 [8,1,8,3,4] = ⟨some 3, 20⟩ ∧ select 0 [] = ⟨none, 0⟩ := by decide +kernel

example : ∃ x, (select 17 (List.replicate 52 9)).value = some x ∧
    RankCertificate (List.replicate 52 9) 17 x ∧
    (select 17 (List.replicate 52 9)).comparisons ≤ 10400 := by
  simpa using select_correct (xs := List.replicate 52 9) (k := 17) (by decide)
