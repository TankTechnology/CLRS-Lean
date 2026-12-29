import CLRSLean.FourthEdition.Chapter_07

open CLRS.Chapter07

example : let out := quickSort [2,1,2,3,0]
          Ordered out ∧ out.Perm [2,1,2,3,0] ∧ out ≠ [0,1,2,3] := by
  obtain ⟨ho, hp⟩ := CLRS.Chapter07.quickSort_correct [2,1,2,3,0]
  exact ⟨ho, hp, fun he => (by decide : ¬ ([0,1,2,3] : List Nat).Perm [2,1,2,3,0])
    (he ▸ hp)⟩

open Classical in
example :
    ((Finset.filter (comparedInQuicksort 4 1 2 (by decide) (by decide)) Finset.univ).card : ℝ) /
      (Nat.factorial 4 : ℝ) = 1 ∧
    ((Finset.filter (comparedInQuicksort 4 0 3 (by decide) (by decide)) Finset.univ).card : ℝ) /
      (Nat.factorial 4 : ℝ) = 1 / 2 := by
  constructor <;> rw [CLRS.Chapter07.compared_prob] <;> norm_num

example :
    randomizedQuicksortComparisonCount (Equiv.refl (Fin 3)) = 3 ∧
    randomizedQuicksortComparisonCount (Equiv.swap (0 : Fin 3) 1) = 2 := by
  simp only [CLRS.Chapter07.randomizedQuicksortComparisonCount_eq_quickSortComparisons]
  native_decide

open CLRS.Chapter07.Indexed

private def first : Schedule := fun _ _ h => ⟨0,h⟩
private def last : Schedule := fun _ n _ => ⟨n-1, by omega⟩
private def mixed := #[98,2,1,4,2,97]

-- The full certificate includes the exterior frame and both operation budgets.
example : Spec mixed 1 4 (sort first mixed 1 4 (by decide)) ∧
    Spec mixed 1 4 (sort last mixed 1 4 (by decide)) ∧
    (sort first mixed 1 4 (by decide)).array = #[98,1,2,2,4,97] ∧
    (sort last mixed 1 4 (by decide)).array = #[98,1,2,2,4,97] :=
  ⟨CLRS.Chapter07.Indexed.sort_correct first (by decide),
   CLRS.Chapter07.Indexed.sort_correct last (by decide), by decide⟩

private def tied := #[8,3,3,3,3,9]

example : (program 4 tied 1 4).mean (fun o => o.comparisons) = 6 ∧
    ¬ (segment tied 1 4).Nodup := by
  refine ⟨?_, by decide⟩
  rw [CLRS.Chapter07.Indexed.mean_equal_keys 3 (by decide) (by decide)]
  norm_num

example : (program 1 tied 1 1).mean (fun o => o.comparisons) = 0 ∧
    (program 0 tied 1 0).mean (fun o => o.comparisons) = 0 := by
  constructor <;>
    rw [CLRS.Chapter07.Indexed.mean_equal_keys 3 (by decide) (by decide)] <;> norm_num
