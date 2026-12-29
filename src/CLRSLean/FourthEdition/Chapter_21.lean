import CLRSLean.Chapter_23
import CLRSLean.FourthEdition.Chapter_21.Section_21_1_Growing_Minimum_Spanning_Trees
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S1_UnionFindBridge
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S2_StatefulKruskal
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.SortedKruskal
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S3_ExecutablePrim
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S4_Completion
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S5_CountedFrontier
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S6_ArrayPrim
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.ArrayPrim.Indexed

/-!
# Chapter 21 — Minimum Spanning Trees

This is the canonical CLRS fourth-edition chapter guide during the migration
period.

## Current source

Sections 21.1--21.2 are native fourth-edition sections (growing a minimum
spanning tree, and Kruskal and Prim with the nested union-find bridge,
incremental costed Kruskal, and executable indexed-queue Prim
developments), imported directly from
[Section 21.1](CLRSLean/FourthEdition/Chapter_21/Section_21_1_Growing_Minimum_Spanning_Trees/)
and
[Section 21.2](CLRSLean/FourthEdition/Chapter_21/Section_21_2_Kruskal_And_Prim/).
The Kruskal bridge imports the fourth-edition disjoint-set sources
(Chapter 19).  Declarations retain the legacy `CLRS.MST` namespace during
the compatibility period; the third-edition-numbered imports
{lit}`CLRSLean.Chapter_23` and {lit}`CLRSLean.Chapter_23.Section_23_*` forward
to these sources.

## Implementation details

The supporting implementation pages remain available outside the main sidebar:

* [Union-Find Refinement](CLRSLean/FourthEdition/Chapter_21/Section_21_2_Kruskal_And_Prim/S1_UnionFindBridge/)
* [Stateful Kruskal](CLRSLean/FourthEdition/Chapter_21/Section_21_2_Kruskal_And_Prim/S2_StatefulKruskal/)
* [Executable Prim](CLRSLean/FourthEdition/Chapter_21/Section_21_2_Kruskal_And_Prim/S3_ExecutablePrim/)

## Coverage boundary

The native sections supply the represented fourth-edition
minimum-spanning-tree sections (Theorem 21.1 safe-edge characterization
and the Kruskal/Prim correctness chains). Prim now derives coverage from
sufficient fuel and constructs the MST of the actual run; no final spanning
certificate or initial optimal tree is supplied by the caller. The graph
premises still include connectedness, an exact component interpretation, and
the existing restriction that crossing edge identifiers belong to the graph.

{lit}`ArrayPrim.execute` uses stored adjacency rows, cached array keys/parents,
and minimum scans. Its own counters prove {lit}`2n² + 5n + 6|E|` cell work,
including index/queue initialization, at most {lit}`n` extractions and
{lit}`2|E|` adjacency visits. Here {lit}`n` is the ambient array size; it equals
{lit}`|V|` for the full index universe. Adjacency representation is input,
not constructed from an unordered edge set by this algorithm. Array allocation,
bit operations and arbitrary weight-function internals are outside this model.

The [indexed execution](CLRSLean/FourthEdition/Chapter_21/Section_21_2_Kruskal_And_Prim/ArrayPrim/Indexed/) reuses the parent cells with the Section 6.5
tournament queue. For the same MST premises, it returns a minimum spanning
tree. Its counter is bounded by {lit}`(2n + 2|E|)(⌈log₂ n⌉ + 2)` for initialized
cells, settled vertices, relaxation visits and queue update frames.

The reference frontier execution also exposes actual full-edge rescans.
The old binary-heap expression remains a conditional backend budget.
Kruskal's {lit}`runUnsorted` counts the comparisons of a stable merge sort,
the edge visits and the union-find scan. The measured comparison count is at
most {lit}`m (⌊log₂ m⌋ + 1)` for an enumeration of length {lit}`m`. The proof
of optimality allows unused identifiers in the edge type and duplicate weights.
List splitting, allocation and set representation costs are excluded.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
