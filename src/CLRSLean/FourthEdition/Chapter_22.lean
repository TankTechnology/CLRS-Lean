import CLRSLean.Chapter_24
import CLRSLean.FourthEdition.Chapter_22.Section_22_1_Bellman_Ford
import CLRSLean.FourthEdition.Chapter_22.Section_22_1_Bellman_Ford.SourceRelative
import CLRSLean.FourthEdition.Chapter_22.Section_22_1_Bellman_Ford.CertifiedFailure
import CLRSLean.FourthEdition.Chapter_22.Section_22_2_SSSP_In_DAGs
import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra
import CLRSLean.FourthEdition.Chapter_22.Section_22_4_Difference_Constraints
import CLRSLean.FourthEdition.Chapter_22.Section_22_5_Shortest_Path_Properties
import CLRSLean.FourthEdition.Chapter_22.Section_22_5_Shortest_Path_Properties.PredecessorTree
import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra.Sparse
import CLRSLean.FourthEdition.Chapter_22.Section_22_2_SSSP_In_DAGs.Counted

/-!
# Chapter 22 — Single-Source Shortest Paths

This is the canonical CLRS fourth-edition chapter guide during the migration
period.

## Current source

Sections 22.1--22.5 are native fourth-edition sections (Bellman–Ford, SSSP
in DAGs, Dijkstra, difference constraints, and the shortest-path property
proofs), imported directly from
[Section 22.1](CLRSLean/FourthEdition/Chapter_22/Section_22_1_Bellman_Ford/),
[Section 22.2](CLRSLean/FourthEdition/Chapter_22/Section_22_2_SSSP_In_DAGs/),
[Section 22.3](CLRSLean/FourthEdition/Chapter_22/Section_22_3_Dijkstra/),
[Section 22.4](CLRSLean/FourthEdition/Chapter_22/Section_22_4_Difference_Constraints/),
and
[Section 22.5](CLRSLean/FourthEdition/Chapter_22/Section_22_5_Shortest_Path_Properties/).
Declarations retain the legacy `CLRS.Chapter24` namespace during the
compatibility period; the third-edition-numbered imports
{lit}`CLRSLean.Chapter_24` and {lit}`CLRSLean.Chapter_24.Section_24_*` forward
to these sources.

## Coverage boundary

[Bellman–Ford](CLRSLean/FourthEdition/Chapter_22/Section_22_1_Bellman_Ford/SourceRelative/)
fails exactly when the source can reach a negative cycle. On success,
{lit}`bellmanFord` gives exact distances and {lit}`bellmanFordPaths` reads simple
paths from saved labels. Synchronous vector rounds and the final check visit
{lit}`|V|·|E|` edges in total. This count excludes allocation, indexing setup
and path reversal.
{lit}`bellmanFordCertified` also returns a path to a negative closed walk
on failure. Its edge-visit count is unchanged. The separate duplicate search
uses at most {lit}`|V|(|V| + 1)/2` vertex comparisons.

{lit}`countedDAG` uses the Chapter 20 DFS finish stack to compute a complete
topological order on an acyclic input. The same certified adjacency rows
drive DFS and relaxation. The returned work is {lit}`4n + 2|E| + 1` including
initialization. Negative weights and unreachable targets are allowed. The
reference {lit}`dagRelax` accepts a supplied order. The original Dijkstra
loop and its separate binary-heap budget remain available.

{lit}`sparseDijkstra` executes with indexed adjacency rows and a tournament
queue. It returns exact distances for nonnegative weights and charges at most
{lit}`(2n + |E|)(⌈log₂ n⌉ + 3)` for initialization, settlements, relaxation visits and
queue update frames. Indexed access and exact real arithmetic are primitives.

Difference constraints use a fresh source reaching every variable, so global
negative-cycle absence is appropriate for their feasibility equivalence.
The old independently minimizing predecessor selector proves tight edges only;
zero-weight cycles show why a separate decreasing-depth parent construction
is required for a source-rooted shortest-path tree. The new {lit}`shortestPathTree`
computes distances, constructs the tight-edge graph, and returns its actual BFS
parents and depths. {lit}`shortestPathTree_correct` proves source-rooted weighted
shortest paths and coverage; strictly decreasing depths prove acyclicity even
with zero-weight cycles. This classical construction adds no runtime claim.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
