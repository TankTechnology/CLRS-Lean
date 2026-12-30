# Traversals, components and signed paths

The [traversal runner](../../scripts/run_traversal.lean) accepts the same
directed graphs as the [integer shortest-path runner](graphs.md). Compare
how BFS and a weighted algorithm answer a query on the same three edges.

```sh
lake build CLRSLean.Experiments.Traversal CLRSLean.Experiments.JsonInput
lake env lean --run scripts/run_traversal.lean <<'JSON'
[
  {"algorithm":"bfs","n":4,"source":0,"edges":[[0,1,4],[1,2,-2],[0,2,6]]},
  {"algorithm":"dag-shortest","n":4,"source":0,"edges":[[0,1,4],[1,2,-2],[0,2,6]]},
  {"algorithm":"floyd-warshall","n":4,"edges":[[0,1,4],[1,2,-2],[0,2,6]]}
]
JSON
```

BFS reaches vertex 2 in one hop along the direct edge. The DAG algorithm
chooses 0 → 1 → 2 for a total cost of 2. The first row of the Floyd–Warshall
matrix is `[0,4,2,null]`. Vertex 3 is unreachable from 0. Its distance from
itself is zero.

## Input and outcomes

A request names an `algorithm`, a vertex count `n` and an `edges` array.
Vertex IDs range from 0 to `n - 1`. Use `[u,v]` for weight 1 or
`[u,v,weight]` for an integer weight. Self-loops and reverse arcs are
allowed. The [shared parser](../../src/CLRSLean/Experiments/Graph/Base.lean)
rejects duplicate ordered pairs, including repeats with different weights.
BFS, DFS, topological sorting and SCC ignore weights. The two shortest-path
algorithms accept negative edges.

| Algorithm | Required source | What the result means |
| --- | --- | --- |
| `bfs` | Yes | FIFO order, hop counts, predecessors and paths. Each newly reached block enters the queue in increasing vertex order. |
| `dfs` | No | A forest in discovery order. Each visit records the vertex, parent and zero-based discovery and finish times. Roots have a null parent. |
| `topological-sort` | No | Repeatedly remove the smallest available source. On `cycle`, `order` is the prefix removed before the algorithm got stuck. |
| `scc` | No | Each block contains exactly the vertices mutually reachable from any of its members. Members are sorted by vertex ID. |
| `dag-shortest` | Yes | Distances, paths, predecessors and a separate label check. A cycle anywhere yields `cycle` with no distances and zero relaxation work. |
| `floyd-warshall` | No | Matrices of distances and paths indexed first by source, then target. A negative cycle anywhere yields `negative-cycle` with no answer matrix. |

A null distance or path denotes an unreachable target. A source has a
singleton path and no predecessor. An empty graph is valid for algorithms
that take no source. Every supplied edge endpoint and every required source must be a
valid vertex.

The runner takes a single object or an array of up to 64 requests. Each
graph may have up to 32 vertices and 512 edges. The Floyd–Warshall limit
is 8 vertices because repeated route concatenations can grow quickly on
negative cycles. The shared JSON reader allows 64 KiB, eight nesting
levels and 32 decimal digits per integer. A malformed request yields
`invalid` with a reason and exit code 2. Valid requests in a parsed batch
still run. Graph cycles are normal algorithm outcomes with exit code 0.

## Separate validation, conversion and execution

Let `n` count vertices and `m` count directed arcs. The list parser inspects
both endpoints per edge. Its duplicate test can compare quadratically
many pairs. The unweighted adjacency vector filters the edge list once
per vertex, or `n m` source comparisons, followed by set construction.
A successful DAG query also materializes a vector of outgoing edge lists
with another `n m` comparisons. The transpose defines incoming neighbors
by filtering vertices. Its use can incur repeated scans. The integer
weight function performs a list lookup.

The returned `work` counts the following abstract operations after conversion.
These bounds exclude set operations, sorting neighbors, functional updates,
lookup internals, list and route copies, exact arithmetic, validation,
certificate checks and JSON conversion.

| Implementation | Measured work | Lean evidence |
| --- | --- | --- |
| [BFS](../../src/CLRSLean/Experiments/Traversal/BFS.lean) | At most `n + m` dequeues and outgoing arc visits. Including the initial source, enqueues equal dequeues. Counting both kinds of queue operation adds at most `n` to this budget. | `bfs_correct`, `bfs_count`, `bfs_queue` |
| [DFS](../../src/CLRSLean/Experiments/Traversal/DFS.lean) | Exactly `3n + m`. Each vertex incurs one root test and one stack entry and exit. Each outgoing arc incurs one neighbor test. | `dfs_correct`, `dfs_count` |
| [Topological sort](../../src/CLRSLean/Experiments/Traversal/Order.lean) | At most `n² + m` source probes and arc removals, including a possible failed scan. | `topological_correct`, `topological_count` |
| [SCC](../../src/CLRSLean/Experiments/Traversal/Components.lean) | At most `2n(n + m)` dequeues and arc visits across two searches per root. Intersections and duplicate removal are separate. | `scc_correct`, `scc_count` |
| [DAG paths](../../src/CLRSLean/Experiments/Traversal/DAG.lean) | `setupWork` uses the topological bound. On success `relaxationWork` counts exactly `n + m` vertex and arc visits, even when some vertices are unreachable. The total adds the two phases. | `dag_correct`, `dag_count` |
| [Floyd–Warshall](../../src/CLRSLean/Experiments/Traversal/Floyd.lean) | Exactly `n³` pivot cell updates. Initialization of `n²` cells and checking up to `n` diagonal entries are separate. | `floyd_correct`, `floyd_count` |

The DFS theorem establishes once-only coverage, parent edges and strict
nesting of each child's interval in its parent's interval. SCC uses the
intersection of forward and reverse BFS for each root. It proves the
chapter's `IsSCCPartition` specification. The chapter's linear complexity
claim for Kosaraju applies to a different algorithm.

## Inspect the evidence

The [reader examples](../../src/CLRSLean/Experiments/Traversal.lean)
summarize BFS dequeue order, DFS visit records, topological elimination
and SCC blocks. These four replays are explanatory summaries. For
Floyd–Warshall, `Floyd.frames` identifies every frame with the distance
projection of the computed table after a prefix of the pivots.
`Floyd.values` connects each table to the chapter recurrence. The runner
returns the initial table and one frame per vertex on success.

The [comparison theorems](../../src/CLRSLean/Experiments/Traversal/Compare.lean)
use the mathematical quantity shared by both algorithms. On nonnegative
directed graphs, `dijkstra_bellmanFord` proves equality of source distances.
On signed graphs, `johnson_floyd` proves equality of all-pairs results,
including global rejection. On connected undirected inputs with natural
weights, `prim_kruskal` proves equality of total tree weights. Parallel
edges and equal weights may lead to different selected IDs.

The [Lean regressions](../../tests/ExperimentTraversal.lean) enumerate
729 three-vertex directed graphs with each non-loop arc absent or weighted
−1 or 2. They compare matrices on all graphs, source rows on nonnegative
graphs and DAG rows on acyclic graphs. Separate examples exercise
self-loops, empty graphs, ties and parallel edges. Run both test layers
after the build above.

```sh
lake build CLRSLean.Audit.Axioms
lake env lean tests/ExperimentTraversal.lean
python3 scripts/test_run_traversal.py
```
