import CLRSLean.Chapter_22
import CLRSLean.FourthEdition.Chapter_20.Section_20_1_Representing_Graphs
import CLRSLean.FourthEdition.Chapter_20.Section_20_2_BFS
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.Cost
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S1_WhitePath
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S2_Intervals
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S3_Bridge
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S4_SCC
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.S5_EdgeClassification
import CLRSLean.FourthEdition.Chapter_20.Section_20_4_Topological_Sort
import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components
import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.MergeSortCongr
import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.LinearKosaraju
import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.Condensation

/-!
# Chapter 20 — Elementary Graph Algorithms

This is the canonical CLRS fourth-edition chapter guide during the migration
period.

## Current source

Sections 20.1--20.5 are native fourth-edition sections (representing
graphs, breadth-first search, depth-first search with its nested
white-path/intervals/bridge/SCC/edge-classification developments,
topological sort, and strongly connected components), imported directly
from
[Section 20.1](CLRSLean/FourthEdition/Chapter_20/Section_20_1_Representing_Graphs/),
[Section 20.2](CLRSLean/FourthEdition/Chapter_20/Section_20_2_BFS/),
[Section 20.3](CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/),
[Section 20.4](CLRSLean/FourthEdition/Chapter_20/Section_20_4_Topological_Sort/),
and
[Section 20.5](CLRSLean/FourthEdition/Chapter_20/Section_20_5_Strongly_Connected_Components/).
Declarations retain the legacy `CLRS.Chapter22` namespace during the
compatibility period; the third-edition-numbered imports
{lit}`CLRSLean.Chapter_22` and {lit}`CLRSLean.Chapter_22.Section_22_*` forward
to these sources.

## Implementation details

The supporting implementation pages remain available outside the main sidebar:

* [White-Path Theorem](CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S1_WhitePath/)
* [DFS Cost Accounting](CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/Cost/)
* [Intervals and Timestamps](CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S2_Intervals/)
* [Discovery-State Bridge](CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S3_Bridge/)
* [SCC Preliminaries](CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S4_SCC/)
* [Edge Classification](CLRSLean/FourthEdition/Chapter_20/Section_20_3_DFS/S5_EdgeClassification/)
* [Merge-Sort Congruence](CLRSLean/FourthEdition/Chapter_20/Section_20_5_Strongly_Connected_Components/MergeSortCongr/)
* [DFS Finish Stacks](CLRSLean/FourthEdition/Chapter_20/Section_20_5_Strongly_Connected_Components/LinearDFS/)
* [Collecting Components in Two Passes](CLRSLean/FourthEdition/Chapter_20/Section_20_5_Strongly_Connected_Components/LinearSCC/)
* [Building the Transpose](CLRSLean/FourthEdition/Chapter_20/Section_20_5_Strongly_Connected_Components/LinearTranspose/)
* [Linear Work for Kosaraju's Algorithm](CLRSLean/FourthEdition/Chapter_20/Section_20_5_Strongly_Connected_Components/LinearKosaraju/)

## Coverage boundary

The native sections supply all represented fourth-edition elementary-graph
sections.  The namespace migration `CLRS.Chapter22` → `CLRS.Chapter20` is
tracked chapter by chapter.

In Section 20.1 a cycle consists of a simple path and a closing edge.
A singleton path represents a cycle exactly when its vertex has a self-loop.
{lit}`CLRS.Chapter22.Graph.isDAG_iff_no_cycle` proves that the DAG assumption
in Section 20.4 is equivalent to the absence of such cycles.

BFS and DFS have counters attached to their represented traversal executions.
Topological sorting and SCC instead prove order/partition correctness and use
{lit}`List.mergeSort` on finish times. Its additional comparisons and ordering
work are not included in the DFS {lit}`V + E` controller count. No complete
linear-time execution theorem for these merge-sorted entry points is claimed.

The original Kosaraju routine filters the entire vertex set once per component.
{lit}`CLRS.Chapter22.Graph.kosarajuComponentsWithFilterCost_cost_eq` counts
exactly {lit}`n * k` candidate vertices for {lit}`n` vertices and {lit}`k`
components. Edgeless graphs attain {lit}`n²`. The counter excludes DFS,
sorting, transpose adjacency construction, and representation costs.

The alternative {lit}`Graph.kosarajuLinear` builds incoming adjacency lists
by visiting each edge once, then uses DFS finish stacks for both passes.
{name}`CLRS.Chapter22.Graph.kosarajuLinear_isSCCPartition` proves the output
is an SCC partition. {name}`CLRS.Chapter22.Graph.kosarajuLinear_cost_eq`
counts exactly {lit}`5|V| + 3|E|` controller operations on that run. Its first
pass alone gives a topological order on DAGs in {lit}`2|V| + |E|` operations.
The model assumes primitive table access and updates, adjacency enumeration
and constant-time stack pushes. It excludes the costs of representing sets.

The condensation graph assigns each vertex its returned component, removes
internal edges and coalesces duplicate crossings. A strict decrease in maximum
DFS finish time proves acyclicity and yields a topological order. The lookup,
filtering and sorting costs are separate from the two-pass controller count.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
