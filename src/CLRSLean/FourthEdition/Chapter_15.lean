import CLRSLean.Chapter_16
import CLRSLean.FourthEdition.Chapter_15.Section_15_1_Activity_Selection
import CLRSLean.FourthEdition.Chapter_15.Section_15_1_Activity_Selection.TextbookModel
import CLRSLean.FourthEdition.Chapter_15.Section_15_1_Activity_Selection.Iterative
import CLRSLean.FourthEdition.Chapter_15.Section_15_2_Greedy_Meta
import CLRSLean.FourthEdition.Chapter_15.Section_15_2_Greedy_Meta.ActivitySelection
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.TextbookCost
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.TextbookLemmas
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.Complexity
import CLRSLean.FourthEdition.Chapter_15.Section_15_3_Huffman_Codes.HeapExecution
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.IndexedEviction

/-!
# Chapter 15 — Greedy Algorithms

This is the canonical CLRS fourth-edition chapter guide during the migration
period.

## Current source

Sections 15.1--15.3 are native fourth-edition sections (activity selection,
the greedy-choice/optimal-substructure meta-theorems, and Huffman codes).
Their textbook-facing companion modules add the iterative activity selector and
exact scan count, a concrete activity-selection instance of the meta-theorem,
Huffman equation (15.4), named Lemma 15.2/15.3 interfaces, and explicit cost
models.  They are imported directly from
[Section 15.1](CLRSLean/FourthEdition/Chapter_15/Section_15_1_Activity_Selection/),
[Section 15.2](CLRSLean/FourthEdition/Chapter_15/Section_15_2_Greedy_Meta/),
and
[Section 15.3](CLRSLean/FourthEdition/Chapter_15/Section_15_3_Huffman_Codes/).
Declarations keep their legacy namespaces (`CLRS.ActivitySelection`,
`CLRS.GreedyMeta`, `CLRS.HuffmanV2`); the third-edition-numbered imports
{lit}`CLRSLean.Chapter_16` and {lit}`CLRSLean.Chapter_16.Section_16_*` forward to
these sources during the compatibility period.

## Coverage boundary

{lit}`Belady.IndexedEviction.execute_correct` proves that backward preprocessing
and an ordered priority queue reproduce the exact resident sequence and misses
of the reference policy. The trace counts two map operations and at most three
priority operations per request, excluding their internal costs.

[Section 15.4](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/)
computes the farthest-in-future policy from an empty cache. For every positive
capacity, {lit}`CLRS.Caching.Belady.execute_isLeast` proves that the resulting miss
count is the minimum among all legal §27.3 schedules. For example, requests
{lit}`[1, 2, 1]` incur three misses at capacity one and two at capacity two.
The proof connects compulsory loads to the fixed-size exchange argument.
The section is split into the sub-modules:

* [Cache Model](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/S1_Cache_Model/)
* [Farthest-In-Future Eviction](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/S2_Farthest_In_Future/)
* [Optimality](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/S3_Optimality/)
* [Arbitrary capacity](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Capacity/)
* [Capacity-one empty start](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/EmptyStart/)

The cost counts cache misses. The original {lit}`fifo_optimal_from_empty` theorem
still describes the capacity-one core model. Pointer operations, RAM time and
hardware caching costs are outside the model.

The third-edition Sections 16.4 (matroids) and 16.5 (task scheduling) are
retained as supplementary online material (reachable through
{lit}`CLRSLean.OnlineMaterial`).

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
