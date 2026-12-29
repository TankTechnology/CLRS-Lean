import CLRSLean.FourthEdition.Chapter_11

open CLRS.Chapter11 CLRS.Probability

example : fintypeExpect (fun a : Fin 3 → Fin 2 => averageSuccessfulSearchCost a) = 3 / 2 ∧
    fintypeExpect (fun a : Fin 1 → Fin 2 => averageSuccessfulSearchCost a) = 1 := by
  constructor <;> rw [CLRS.Chapter11.expectedRandomSuccessfulSearchCost (by decide) (by decide)] <;>
    norm_num

-- No successful search can be sampled from zero positions.
example : IsEmpty (Fin 0) := inferInstance

example : Function.Bijective (doubleHashProbe (1 : ZMod 6) 5) ∧
    ¬ Function.Injective (doubleHashProbe (1 : ZMod 6) 2) := by
  refine ⟨CLRS.Chapter11.doubleHashProbe_bijective _ _ ?_, ?_⟩
  · exact ⟨⟨5,5,by decide,by decide⟩, rfl⟩
  · intro hi
    exact (show (0 : ZMod 6) ≠ 3 by decide) (hi (by decide))

private def slots (i : Nat) : Option Nat := if i = 2 then some 13 else none
private def full (i : Nat) : Option Nat := some (i + 11)

example : openSearch (openInsert slots [2,0,1] 17) [2,0,1] 17 = true ∧
    openInsert slots [2,0,1] 17 0 = some 17 ∧ openInsert slots [2,0,1] 17 2 = some 13 :=
  ⟨CLRS.Chapter11.openSearch_openInsert _ _ _ (by decide) ⟨0, by decide, rfl⟩, rfl, rfl⟩

example : (¬ ∃ i ∈ [2,0,1], full i = none) ∧
    openSearch (openInsert full [2,0,1] 17) [2,0,1] 17 = false :=
  ⟨by simp [full], rfl⟩

open CLRS.Chapter11.PerfectConstruction

private def primary : Fin 2 → Fin 2 := fun _ => 0
private def noTrials : (j : Fin 2) → Fin 0 → Hash (bucketCard primary j) :=
  fun _ i => Fin.elim0 i
private def keys : Vector Nat 2 := #v[42,53]
private def encode (x : Nat) : Option (Fin 2) :=
  if x < 10 then none else some ⟨x % 2, by omega⟩

-- The correctness premise on the encoder is separate from the probe limit.
example (x : Nat) :
    let q := (buildIndexed primary noTrials).lookupKey keys encode x
    (q.1 = some x ↔ ∃ i : Fin 2, keys[i.val] = x) ∧ q.2 ≤ 6 :=
  ⟨buildIndexed_lookupKey primary noTrials keys encode (by decide +kernel) x,
    CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey_probes _ _ _ _ _⟩

example : let table := buildIndexed primary noTrials
          table.lookupKey keys encode 42 = (some 42, 6) ∧
            table.lookupKey keys encode 53 = (some 53, 6) ∧
            table.lookupKey keys encode 55 = (none, 6) ∧
            table.lookupKey keys encode 5 = (none, 0) := by native_decide

-- Zero random trials still require constructing the fallback table.
example : (buildTwoLevel primary noTrials).work = 29 ∧
    (buildIndexed primary noTrials).work = 39 := by native_decide

private def budgets (t : Nat) : Prop :=
  fintypeExpect (fun a : Fin 2 → Fin 2 =>
    fintypeExpect (fun A : (j : Fin 2) → Fin t → Hash (bucketCard a j) =>
      ((buildTwoLevel a A).work : ℝ))) < 90 ∧
  fintypeExpect (fun a : Fin 2 → Fin 2 =>
    fintypeExpect (fun A : (j : Fin 2) → Fin t → Hash (bucketCard a j) =>
      ((buildIndexed a A).work : ℝ))) < 100

example : budgets 0 ∧ budgets 2 := by
  have bound (t : Nat) : budgets t := by
    constructor
    · rw [show (90 : ℝ) = 45 * (↑(2 : ℕ) : ℝ) by norm_num]
      exact CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_lt
        (n := 2) (by decide) t
    · rw [show (100 : ℝ) = 50 * (↑(2 : ℕ) : ℝ) by norm_num]
      exact CLRS.Chapter11.PerfectConstruction.expected_buildIndexed_work_lt
        (n := 2) (by decide) t
  exact ⟨bound 0, bound 2⟩
