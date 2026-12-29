import CLRSLean.FourthEdition.Chapter_11.Section_11_5_Perfect_Hashing.Construction

open CLRS.Chapter11 CLRS.Chapter11.PerfectConstruction

private def bad : Hash 2 := fun _ => 0

example : (build [bad, fallback 2]).attempts = 2 := by native_decide
example : (build [bad, fallback 2]).work = 22 := by native_decide
example : (build [fallback 2, bad]).attempts = 1 := by native_decide
example : (build [fallback 2, bad]).work = 11 := by native_decide
example : (build ([] : List (Hash 2))).selected.slots =
    #[some 0, some 1, none, none] := by native_decide
example : (buildTrace (fun _ : Fin 2 => bad)).attempts = 3 := by native_decide
example : (buildTrace (fun _ : Fin 2 => bad)).work = 33 := by native_decide
example : (buildTrace (fun _ : Fin 2 => bad)).selected.success = true := by native_decide
example (i : Fin 2) : perfectSearch (tableOfBuild [bad]) i := tableOfBuild_search _ _
example : (build ([] : List (Hash 0))).work = 0 := by native_decide
example : (build ([] : List (Hash 1))).work = 3 := by native_decide

private def primary : Fin 2 → Fin 2 := fun _ => 0
private def noTrials : (j : Fin 2) → Fin 0 → Hash (bucketCard primary j) :=
  fun _ i => Fin.elim0 i

example : (preparePrimary primary).sizes = #[2, 0] := by native_decide
example : (preparePrimary primary).buckets = #[[0, 1], []] := by native_decide
example : (preparePrimary primary).work = 16 := by native_decide
example : (buildTwoLevel primary noTrials).work = 29 := by native_decide
example : (buildTwoLevel (fun i : Fin 0 => i)
    (fun _ i : Fin 0 => Fin.elim0 i)).work = 0 := by native_decide

#check buildTrace_attempts
#check buildTrace_work_le
#check tableOfBuild_search
#check buildTwoLevel_stores
#check expected_buildTwoLevel_work_le_budget
#check expected_buildTwoLevel_work_lt

example : recoverPayload (buildTwoLevel primary noTrials)
    ⟨0, buildTrace (noTrials 0)⟩ ⟨1, by native_decide⟩ = some 1 := by native_decide
#check buildTwoLevel_recovers_original
#check buildTrace_eq

-- A successful first candidate must not materialize the unused trace suffix.
example : (buildTrace (fun _ : Fin 1000000000 => fallback 2)).attempts = 1 := by native_decide
example : (buildTrace (fun _ : Fin 1000000000 => fallback 2)).work = 11 := by native_decide

-- The two original keys collide in the primary table. Neither caller needs
-- to know the local rank, the selected hash, or the secondary table entry.
private def indexed := buildIndexed primary noTrials
example : indexed.ranks = #[0, 1] := by decide +kernel
example : indexed.work = 39 := by decide +kernel
example : indexed.lookup 0 = (some 0, 5) := by decide +kernel
example : indexed.lookup 1 = (some 1, 5) := by decide +kernel

private def colors : Vector Nat 2 := #v[100, 201]
private def parity (x : Nat) : Option (Fin 2) := some ⟨x % 2, by omega⟩
example : indexed.lookupKey colors parity 201 = (some 201, 6) := by decide +kernel
-- 203 has the same candidate as 201. The payload comparison must reject it.
example : indexed.lookupKey colors parity 203 = (none, 6) := by decide +kernel
example : indexed.lookupKey colors (fun _ => none) 42 = (none, 0) := by decide +kernel

-- A nonconsecutive primary bucket and a successful non-identity candidate.
private def mixed (i : Fin 3) : Fin 3 := if i = 1 then 1 else 0
private def trials (j : Fin 3) (_ : Fin 1) : Hash (bucketCard mixed j) :=
  fun i => fallback _ (Fin.rev i)
example : (buildIndexed mixed trials).ranks = #[0, 0, 1] := by decide +kernel
example : (buildIndexed mixed trials).lookup 2 = (some 2, 5) := by decide +kernel
example : (buildIndexed (id : Fin 0 → Fin 0)
    (fun _ i : Fin 0 => Fin.elim0 i)).work = 0 := by decide +kernel

example (x : Nat) :
    (indexed.lookupKey colors parity x).1 = some x ↔ ∃ i : Fin 2, colors[i.val] = x :=
  buildIndexed_lookupKey primary noTrials colors parity (by decide +kernel) x
