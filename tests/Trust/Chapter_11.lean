import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_11

/-! # Chapter 11 flagship trust surface -/

#check CLRS.Chapter11.affineHashMod_isUniversal
#check CLRS.Chapter11.uniformProbeTailProbability_eq_probeTail
#check CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_eq
#check CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_le
#check CLRS.Chapter11.uniformSuccessfulExpectedProbes_le_ln
#check CLRS.Chapter11.expectedSuccessfulProbes_le_ln
#check CLRS.Chapter11.perfectHash_expected_total_space_lt_2n

#assert_axioms CLRS.Chapter11.affineHashMod_isUniversal
#assert_axioms CLRS.Chapter11.uniformProbeTailProbability_eq_probeTail
#assert_axioms CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_eq
#assert_axioms CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_le
#assert_axioms CLRS.Chapter11.uniformSuccessfulExpectedProbes_le_ln
#assert_axioms CLRS.Chapter11.expectedSuccessfulProbes_le_ln
#assert_axioms CLRS.Chapter11.perfectHash_expected_total_space_lt_2n

example : CLRS.Chapter11.divisionHash 10 42 = 2 := by
  decide

#check CLRS.Chapter11.PerfectConstruction.buildTrace_attempts
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTrace_attempts
#check CLRS.Chapter11.PerfectConstruction.tableOfBuild_search
#assert_axioms CLRS.Chapter11.PerfectConstruction.tableOfBuild_search
#check CLRS.Chapter11.PerfectConstruction.buildTwoLevel_success
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTwoLevel_success
#check CLRS.Chapter11.PerfectConstruction.buildTwoLevel_stores
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTwoLevel_stores
#check CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_le_budget
#assert_axioms CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_le_budget
#check CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_lt
#assert_axioms CLRS.Chapter11.PerfectConstruction.expected_buildTwoLevel_work_lt

#check CLRS.Chapter11.PerfectConstruction.buildTwoLevel_recovers_original
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildTwoLevel_recovers_original

#check CLRS.Chapter11.PerfectConstruction.buildIndexed_space
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_space
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_work
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_work
#check CLRS.Chapter11.PerfectConstruction.expected_buildIndexed_work_lt
#assert_axioms CLRS.Chapter11.PerfectConstruction.expected_buildIndexed_work_lt
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_lookup
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_lookup
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey
#check CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey_probes
#assert_axioms CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey_probes

open CLRS.Chapter11.PerfectConstruction in
example {n t : Nat} {K : Type} [DecidableEq K] (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (keys : Vector K n)
    (encode : K → Option (Fin n)) (h : ∀ i : Fin n, encode keys[i.val] = some i) (x : K) :
    ((buildIndexed a A).lookupKey keys encode x).1 = some x ↔ ∃ i : Fin n, keys[i.val] = x :=
  CLRS.Chapter11.PerfectConstruction.buildIndexed_lookupKey a A keys encode h x
