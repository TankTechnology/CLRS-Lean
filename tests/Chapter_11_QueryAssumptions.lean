import CLRSLean.FourthEdition.Chapter_11

open CLRS.Chapter11 CLRS.Probability

example (t : DirectAddressTable Nat) :
    directSearch (directDelete 3 t) 4 = directSearch t 4 :=
  search_delete_other (by decide) t

-- The fixed absent query can be compared with repeated stored keys.
example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : ι → Nat → Fin 3) (h : IsUniversal H) :
    fintypeExpect (fun t : ι => 1 + ∑ _ : Fin 2, indicator (H t 0 = H t 1)) ≤
      1 + (2 : ℝ) / 3 := by
  simpa using universal_expected_search_cost H h 0 (fun _ : Fin 2 => 1) (by decide)

example : IsUniversal (affineHashMod 5 2) := affineHashMod_isUniversal 5 2 (by decide)

-- The uniform permutation space models unsuccessful search only below full load.
example :
    fintypeExpect (fun σ : Equiv.Perm (Fin 3) =>
      (uniformUnsuccessfulProbeCount {0, 2} σ : Real)) ≤ 1 / (1 - openLoadFactor 3 2) :=
  uniformUnsuccessfulExpectedProbes_le _ (by decide)
