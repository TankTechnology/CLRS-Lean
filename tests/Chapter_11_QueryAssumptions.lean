import CLRSLean.FourthEdition.Chapter_11

open CLRS.Chapter11 CLRS.Probability

example (t : DirectAddressTable Nat) :
    directSearch (directDelete 3 t) 4 = directSearch t 4 :=
  search_delete_other (by decide) t

-- Query 0 against two copies of 1 under a concrete universal family.
example :
    fintypeExpect (fun t => 1 + ∑ _ : Fin 2,
      indicator (affineHashMod 5 3 t 0 = affineHashMod 5 3 t 1)) ≤
      1 + (2 : ℝ) / 3 := by
  letI : Nonempty {a : ZMod 5 // a ≠ 0} := ⟨⟨1, by decide⟩⟩
  exact universal_expected_search_cost (affineHashMod 5 3)
    (affineHashMod_isUniversal 5 3 (by decide)) 0 (fun _ : Fin 2 => 1) (by decide)

example : IsUniversal (affineHashMod 5 2) := affineHashMod_isUniversal 5 2 (by decide)

-- The uniform permutation space models unsuccessful search only below full load.
example :
    fintypeExpect (fun σ : Equiv.Perm (Fin 3) =>
      (uniformUnsuccessfulProbeCount {0, 2} σ : Real)) ≤ 1 / (1 - openLoadFactor 3 2) :=
  uniformUnsuccessfulExpectedProbes_le _ (by decide)

example (t : DirectAddressTable Nat) : directSearch (directDelete 3 t) 3 = none :=
  search_delete_same 3 t

-- The repeated stored key cannot itself be the absent query.
example : ¬ ∀ i : Fin 2, (fun _ : Fin 2 => (1 : ZMod 5)) i ≠ 1 := by decide

example : fintypeExpect (fun t => indicator (affineHashMod 5 2 t 0 = affineHashMod 5 2 t 1))
    ≤ 1 / (2 : ℝ) :=
  affineHashMod_isUniversal 5 2 (by decide) 0 1 (by decide)

-- Equal inputs collide with certainty under every choice from the family.
example (t : {a : ZMod 5 // a ≠ 0} × ZMod 5) :
    indicator (affineHashMod 5 2 t 0 = affineHashMod 5 2 t 0) = 1 := by
  simp [indicator]

example : fintypeExpect (fun σ : Equiv.Perm (Fin 3) =>
    (uniformUnsuccessfulProbeCount {0, 2} σ : ℝ)) ≤ 3 := by
  have h := uniformUnsuccessfulExpectedProbes_le (m := 3) {0, 2} (by decide)
  rw [show ({0,2} : Finset (Fin 3)).card = 2 by decide] at h
  norm_num [openLoadFactor] at h
  exact h

example : ¬ ({0, 1, 2} : Finset (Fin 3)).card < 3 := by decide
