import CLRSLean.FourthEdition.Chapter_06.Section_06_1_Heaps
import CLRSLean.FourthEdition.Chapter_06.Section_06_2_Maintaining_Heap_Property
import CLRSLean.FourthEdition.Chapter_06.Section_06_3_Building_A_Heap
import CLRSLean.FourthEdition.Chapter_06.Section_06_4_Heapsort
import CLRSLean.FourthEdition.Chapter_06.Section_06_4_Heapsort.CostedExecution
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.ActivePrefix
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.Insert
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.IndexedMin
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.QueueTrace

/-!
# Chapter 6 — Heapsort

This is the canonical CLRS fourth-edition chapter guide during the migration
period.

## Current source

Sections 6.1--6.5 are native fourth-edition sections (heaps, maintaining the
heap property, building a heap, the heapsort algorithm, and priority queues),
imported directly from
[Section 6.1](CLRSLean/FourthEdition/Chapter_06/Section_06_1_Heaps/),
[Section 6.2](CLRSLean/FourthEdition/Chapter_06/Section_06_2_Maintaining_Heap_Property/),
[Section 6.3](CLRSLean/FourthEdition/Chapter_06/Section_06_3_Building_A_Heap/),
[Section 6.4](CLRSLean/FourthEdition/Chapter_06/Section_06_4_Heapsort/), and
[Section 6.5](CLRSLean/FourthEdition/Chapter_06/Section_06_5_Priority_Queues/).
Section 6.4 includes the nested costed-execution development.  Declarations
retain the `CLRS.Chapter06` namespace during the compatibility period; the
third-edition-numbered imports {lit}`CLRSLean.Chapter_06` and
{lit}`CLRSLean.Chapter_06.Section_06_*` forward to these sources.

## Implementation details

The following pages give the implementation details.

* [Costed Heapsort Execution](CLRSLean/FourthEdition/Chapter_06/Section_06_4_Heapsort/CostedExecution/)
* [Active keys under increase-key, extraction and deletion](CLRSLean/FourthEdition/Chapter_06/Section_06_5_Priority_Queues/ActivePrefix/)
* [Array-level MAX-HEAP-INSERT](CLRSLean/FourthEdition/Chapter_06/Section_06_5_Priority_Queues/Insert/),
  including checked active-prefix semantics and logarithmic bubbling cost

## Coverage boundary

For every valid heap and legal request, {lit}`arrayHeapIncreaseKey?_active_correct`,
{lit}`arrayHeapExtractMax?_active_correct` and {lit}`arrayHeapDelete?_active_correct`
prove success, heap order, the exact change to the active key multiset and
preservation of the old inactive suffix. Deletion removes a single occurrence
of the indexed key, even when several keys tie for the maximum.
The {lit}`QueueTrace` interpreter records each reply and the separate
bubble-up and heapify frame counts. Erasing the counters agrees with the
checked queue operations. The cost of every mixed trace is bounded by a
sum of logarithmic allowances over the sizes just before each operation.
Illegal commands leave every cell untouched and charge zero frames.

{lit}`ArrayMaxHeapFrom a heapSize start` constrains all parent indices at least
{lit}`start`, including parents outside its descendant subtree. Heapify repair
uses this stronger invariant, which is maintained by bottom-up construction.
The storage model uses a persistent backing list; proved execution counters
charge controller frames, excluding list traversal/copying, allocation, and
imperative RAM costs.

The indexed minimum queue gives each vertex a fixed leaf. Updating a slot
visits exactly {lit}`⌈log₂ n⌉ + 1` nodes, including that leaf. The root holds
a minimum active key. Both Prim and Dijkstra use this implementation.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
