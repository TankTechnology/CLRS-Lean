import CLRSLean.FourthEdition.Chapter_11.Section_11_5_Perfect_Hashing.Construction
import CLRSLean.FourthEdition.Chapter_11.Section_11_1_Direct_Address_Tables
import CLRSLean.FourthEdition.Chapter_11.Section_11_2_Chained_Hash_Tables
import CLRSLean.FourthEdition.Chapter_11.Section_11_3_Hash_Functions
import CLRSLean.FourthEdition.Chapter_11.Section_11_4_Open_Addressing
import CLRSLean.FourthEdition.Chapter_11.Section_11_4_Open_Addressing.UniformProbe
import CLRSLean.FourthEdition.Chapter_11.Section_11_5_Perfect_Hashing
import CLRSLean.FourthEdition.Chapter_11.Section_11_5_Perfect_Hashing.ExternalKeys

/-!
# Chapter 11 — Hash Tables

Native fourth-edition chapter guide.

## Current source

This guide sources fourth-edition §11.1–§11.5 from the native section modules
under {lit}`CLRSLean.FourthEdition.Chapter_11`.  Declarations retain the
{lit}`CLRS.Chapter11` namespace; the legacy import {lit}`CLRSLean.Chapter_11`
and its {lit}`Section_11_*` modules forward to these sources during the
compatibility period.

Chapter 11 introduces direct-address tables and hash tables.  The current
CLRS-Lean pass separates deterministic table correctness from probabilistic
performance analysis.  Section 11.2 now includes a finite-uniform bucket
interface: when the searched bucket is uniformly distributed, expected chain
length is exactly the load factor, and one insertion increases load factor and
unsuccessful-search cost by {lit}`1/m`.

## Sections

* 11.1 Direct-address tables: {lit}`proved` for the functional table model.
  Main results: {lit}`CLRS.Chapter11.search_insert_same`,
  {lit}`CLRS.Chapter11.search_insert_other`,
  {lit}`CLRS.Chapter11.search_delete_same`.
* 11.2 Hash tables: {lit}`proved` for the advertised functional and finite
  probability models.
  Main results: {lit}`CLRS.Chapter11.bucket_hashInsert_same`,
  {lit}`CLRS.Chapter11.hashSearch_hashInsert_self`,
  {lit}`CLRS.Chapter11.hashSearch_hashInsert_iff`,
  {lit}`CLRS.Chapter11.hashSearch_hashDelete_self`,
  {lit}`CLRS.Chapter11.hashSearch_hashDelete_iff`,
  {lit}`CLRS.Chapter11.uniformAverageFin_indicator_singleton`,
  {lit}`CLRS.Chapter11.uniformAverageFin_add`,
  {lit}`CLRS.Chapter11.uniformAverageFin_nonneg`,
  {lit}`CLRS.Chapter11.finiteHashLoadFactor_nonneg`,
  {lit}`CLRS.Chapter11.expectedSearchChainLength_eq_loadFactor`,
  {lit}`CLRS.Chapter11.expectedSearchChainLength_nonneg`,
  {lit}`CLRS.Chapter11.expectedUnsuccessfulSearchCost_eq_one_plus_loadFactor`,
  {lit}`CLRS.Chapter11.expectedUnsuccessfulSearchCost_ge_one`,
  {lit}`CLRS.Chapter11.expectedSearchChainLength_finiteHashInsert`,
  {lit}`CLRS.Chapter11.finiteHashLoadFactor_finiteHashInsert`,
  {lit}`CLRS.Chapter11.expectedUnsuccessfulSearchCost_finiteHashInsert`,
  {lit}`CLRS.Chapter11.expectedRandomChainLength_eq_loadFactor`,
  {lit}`CLRS.Chapter11.expectedRandomUnsuccessfulSearchCost`,
  {lit}`CLRS.Chapter11.pairCollisionProb`,
  {lit}`CLRS.Chapter11.expectedRandomSuccessfulSearchCost`,
  {lit}`CLRS.Chapter11.universal_expected_collisions`,
  and {lit}`CLRS.Chapter11.universal_expected_search_cost`.
* 11.3 Hash functions: {lit}`proved`.
  Main results: {lit}`CLRS.Chapter11.divisionHash_lt`,
  {lit}`CLRS.Chapter11.multiplicationHash_lt`,
  {lit}`CLRS.Chapter11.affineHash_isUniversal`,
  {lit}`CLRS.Chapter11.affineHash_expected_collisions`,
  {lit}`CLRS.Chapter11.affineHash_expected_search_cost`,
  and {lit}`CLRS.Chapter11.affineHashMod_isUniversal` (CLRS Theorem 11.5, the
  general mod-`m` affine family).
* 11.4 Open addressing: {lit}`proved`.
  Main results: {lit}`CLRS.Chapter11.openSearch_openInsert`,
  {lit}`CLRS.Chapter11.openSearch_eq_false_of_absent`,
  {lit}`CLRS.Chapter11.linearProbe_bijective`,
  {lit}`CLRS.Chapter11.doubleHashProbe_bijective`,
  {lit}`CLRS.Chapter11.firstProbesOccupied_card`,
  {lit}`CLRS.Chapter11.uniformProbeTailProbability_eq_probeTail`,
  {lit}`CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_eq`,
  {lit}`CLRS.Chapter11.uniformUnsuccessfulExpectedProbes_le`,
  {lit}`CLRS.Chapter11.expectedUnsuccessfulProbes_le`,
  {lit}`CLRS.Chapter11.expectedSuccessfulProbes_le`,
  and {lit}`CLRS.Chapter11.expectedSuccessfulProbes_le_ln` (CLRS Theorem 11.8,
  logarithmic form).
* 11.5 Perfect hashing: {lit}`proved`.
  Main results: {lit}`CLRS.Chapter11.perfectSearch_iff_mem`,
  {lit}`CLRS.Chapter11.perfectHash_collision_free_prob_ge_half`,
  {lit}`CLRS.Chapter11.perfectHash_expected_total_space_lt_2n`, and the
  {lit}`PerfectConstruction` companion's successful finite-trial array
  construction and expected executed-work bounds.

## Current Gaps

The deterministic insert/delete/search layer is compiler-clean, and the
finite-uniform bucket layer proves the load-factor, nonnegativity, and
single-insert expected-cost interfaces.  The SUHA layer proves the expected
chain length, unsuccessful-search cost {lit}`1 + α`, and successful-search cost
{lit}`1 + (n-1)/(2m)` as true expectations, and a universal random-hash-*function*
family bounds expected collisions by {lit}`α` and search cost by {lit}`1 + α`.
Section 11.3 supplies a concrete universal family (the prime-field affine family
{lit}`h_{a,b}(k) = a * k + b`) that discharges the {lit}`IsUniversal` hypothesis,
so the universal-hashing bounds are no longer conditional.  Section 11.4
formalises the open addressing model with probe sequences (linear, quadratic,
double hashing).  Its uniform-hashing assumption is now realized by the finite
sample space {lit}`Equiv.Perm (Fin m)`: every injective prefix has exactly
{lit}`(m-i)!` full-permutation extensions, the occupied-prefix probability is
proved equal to the without-replacement product {lit}`probeTail`, and the
expected concrete probe count is proved equal to the chapter's tail sum.  This
gives explicit-sample-space versions of the expected-probe bounds:
unsuccessful search and insertion {lit}`≤ 1/(1-α)` (CLRS Theorems 11.6-11.7)
and successful search `(1/α) · ∑_{j<n} 1/(m-j)` (CLRS Theorem 11.8 harmonic
form), refined to the closed form `(1/α) · ln(1/(1-α))`
({lit}`CLRS.Chapter11.uniformSuccessfulExpectedProbes_le_ln`).  Section 11.5
formalises the two-level perfect-hashing scheme: a primary
hash into `m = n` buckets plus per-bucket secondary tables of size `n_j²`, which
are collision-free with probability ≥ 1/2 (Theorem 11.9) and collectively use
expected `O(n)` space (Theorem 11.10). Secondary injectivity is required only
for stored keys in their primary bucket, allowing unstored keys to collide.

The {lit}`PerfectConstruction` companion builds primary payload buckets and
secondary arrays, trying supplied random local-index hashes before a guaranteed
injective fallback. Actual attempts agree with the finite trial-count model.
Counted collision checks, initialization, placement, and assembly have conditional
expectation at most `9 * constructionCost`, and nested uniform expectation below
`45n` for positive `n`. The older theorem named
{lit}`perfectHash_expected_construction_time_le_const_n` bounds the abstract
budget itself by `5n`; it is not the executed counter.

The [indexed constructor](CLRSLean/FourthEdition/Chapter_11/Section_11_5_Perfect_Hashing/Construction/Lookup/)
adds a dense rank array and indexed payload rows. {lit}`buildIndexed_space`
counts `3n` additional cells. The extra pass costs `5n` counted operations, so
{lit}`expected_buildIndexed_work_lt` gives an expected bound below `50n` for
positive `n`. {lit}`buildIndexed_lookup` takes an original `Fin n` key and follows
the selected secondary slot to the stored payload in exactly five indexed reads.
For other key types, {lit}`buildIndexed_lookupKey` checks a supplied vector of
`n` keys in at most one more probe. Correctness requires an encoder recovering
the position of every stored key. Nonmembers may collide. These bounds exclude
generation and evaluation of hash programs, encoding and equality costs,
persistent allocation and machine arithmetic.

For distinct field elements, {lit}`ExternalKeys.build_lookup` proves exact
membership with no key encoder. The primary and secondary stages both use
affine hashes of the query. A lookup uses at most two indexed reads and
two hash evaluations. Expected final storage is at most {lit}`3n` row records
and slots combined. Each bucket tries its supplied seeds first. Independent
uniform tapes of length {lit}`k` reach exhaustive fallback with probability
at most {lit}`2^(-k)`. The construction counter includes both distribution
passes and every attempted secondary hash. It excludes seed generation and
comparison costs. The dense construction time bound above applies only
to the indexed constructor.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
