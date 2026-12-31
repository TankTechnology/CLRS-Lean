# Integer graph experiments

Take an edge list from the command line to a shortest path or a spanning
tree. The [Lean library](../../src/CLRSLean/Experiments/Graph.lean) connects
the output to the existing mathematical specifications of Chapters 21–23.

## Run a graph locally

From the repository root, build the library once and send JSON to the
[local runner](../../scripts/run_graph.lean).

```sh
lake build CLRSLean.Experiments
lake env lean --run scripts/run_graph.lean <<'JSON'
{
  "algorithm": "dijkstra", "n": 5, "source": 0,
  "edges": [[0,1,5], [0,2,2], [1,3,1], [2,1,1], [2,3,7]]
}
JSON
```

Vertices are numbered from zero through `n - 1`. Each edge is an array
`[from, to, weight]`. Both endpoints must be in range. In the output, a
`null` distance means the vertex is unreachable.

| Algorithm | Source field | Edges and weights | Additional output |
| --- | --- | --- | --- |
| `dijkstra` | Required | Directed, nonnegative integers | Paths, parents, settlement order, distance frames and checker outcome |
| `bellman-ford` | Required | Directed, signed integers | Paths, parents, round snapshots and checker outcome, or a reachable negative cycle report |
| `johnson` | Omit | Directed, signed integers | Distance matrix or global negative cycle report |
| `prim` | Required root | Undirected, natural numbers | Input edge IDs in growth order and total weight |
| `kruskal` | Omit | Undirected, natural numbers | Input edge IDs in ascending ID order and total weight |

Directed inputs allow self-loops and reject duplicate ordered pairs.
Undirected inputs allow parallel edges and self-loops. Their IDs are their
zero-based positions in the input. A disconnected undirected input yields
`disconnected` when the runner gets fewer than `n - 1` selected IDs. The
optimality theorems assume connectivity. The runner rejects an empty
undirected graph.

A single request produces one JSON object. Send an array for several
requests in one process. The limits are 64 vertices, 512 edges per graph,
64 requests, 65,536 input bytes and eight nesting levels. Integers have
at most 32 decimal digits and no exponent. Invalid requests return `status = invalid` and
an error message. The process exits with status 2 if any request is
invalid. Negative cycles and disconnectedness are algorithm outcomes.

## Follow the distance changes

In the example, vertex 1 is initially reachable for 5. Settling vertex 2
lowers the cost to 3 using the path 0 → 2 → 1. The next settlement lowers
the cost of vertex 3 to 4. The final two rows show why the settlement order
matters even when the tentative distances stay the same.

| Settled vertex | To 0 | To 1 | To 2 | To 3 | To 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 5 | 2 | ∞ | ∞ |
| 2 | 0 | 3 | 2 | 9 | ∞ |
| 1 | 0 | 3 | 2 | 4 | ∞ |
| 3 | 0 | 3 | 2 | 4 | ∞ |
| 4 | 0 | 3 | 2 | 4 | ∞ |

The [frame theorems](../../src/CLRSLean/Experiments/Graph/Frames.lean)
give an interpretation to each intermediate vector. In
`dijkstraRun_frames`, the prefix of the settlement order recovers the
settled set in every frame. Each settled distance is already exact, each
remaining estimate is at least its true distance, and each frontier edge
satisfies the relaxation inequality. In `BF.frames_refine`, the sequence of
integer rows, embedded into the real-valued specification, agrees exactly
with the Bellman–Ford recurrence from round zero onward. This applies to
both the ordinary source and Johnson's additional source.

The `checked` field comes from a separate [certificate
checker](../../src/CLRSLean/Experiments/Graph/Certificate.lean) that reads
the final labels and the graph. For each finite non-root label it checks
the parent edge, the exact extension of the parent's route, and the
distance increment. It checks every directed edge for an improving
relaxation. The theorem `check_sound` gives the book's `IsShortestDist`
and the validity of every finite route. By `parent_rank`, following a
parent strictly decreases the route length even on a zero-cost cycle.
Every nonnegative Dijkstra run passes by `dijkstraRun_checked`.
Bellman–Ford has a separate proof of the stored paths in
`bellmanFordRun_paths`. Its checker outcome is an additional runtime test.

## Change the scope of cycle detection

```sh
lake env lean --run scripts/run_graph.lean <<'JSON'
[
  {"algorithm": "bellman-ford", "n": 2, "source": 0, "edges": [[1,1,-1]]},
  {"algorithm": "bellman-ford", "n": 2, "source": 1, "edges": [[1,1,-1]]},
  {"algorithm": "johnson", "n": 2, "edges": [[1,1,-1]]}
]
JSON
```

Bellman–Ford succeeds from 0 with distances `[0,null]`. From 1 it
detects the loop. Both executions visit two edges counting repetitions.
Johnson introduces a source that reaches both vertices and reports a
negative cycle after nine visits. The two outcomes correspond to
`ReachableNegativeCycle` and the negation of `NoNegCycle`, respectively.
The runner reports the scope and work on failure. It does not extract
the actual cycle.

## What the proofs count

Let `n` be the number of vertices and `m` the number of input edges.
Names below are in the namespace `CLRS.Experiments.Graph`.

| Implementation and theorem | Cost result |
| --- | --- |
| [Dijkstra](../../src/CLRSLean/Experiments/Graph/Dijkstra.lean) · `dijkstra_count` | Exactly `n²` target cells across all materialized distance rows |
| [Bellman–Ford](../../src/CLRSLean/Experiments/Graph/BellmanFord.lean) · `bellmanFordRun_count` | Exactly `n m` edge visits, including the final scan |
| [Johnson](../../src/CLRSLean/Experiments/Graph/Johnson.lean) · `johnsonRun_count` | `(n + 1)(n + m)` augmented edge visits and, on success, `n³` dense target probes |
| [Prim](../../src/CLRSLean/Experiments/Graph/Spanning.lean) · `prim_count` | At most `(2n + 2m)(⌈log₂ n⌉ + 2)` initializations, settlements, incidences and queue update frames |
| [Kruskal](../../src/CLRSLean/Experiments/Graph/Spanning.lean) · `kruskal_count` | Merge comparisons, edge visits and union-find operations bounded by the chapter's sort budget plus `m + 18(m + n) α(n)` |

The default Dijkstra counter counts target cells. It omits the linear
minimum scan and list searches inside a target probe. The separate
real-valued sparse Dijkstra theorem uses a tournament queue. Its bound
applies to that implementation only.
[Input preservation](../../src/CLRSLean/Experiments/Graph/Input.lean)
and `links_preserves` recover the original lists and weights after
successful parsing. The JSON adapter is tested separately.

## Measure the queue and adjacency table

Add `"details": true` to a Dijkstra or Johnson request to run the
[indexed implementation](../../src/CLRSLean/Experiments/Graph/DenseWork.lean).
It builds a vector of adjacency rows and materializes the current label
row at every settlement. Johnson builds the potential vector and reweighted
table once, runs one queue per source, and restores distances from those
stored results. No second solver run is needed. `Dense.dijkstra_spec`
preserves the entire original run, including paths, frames and tie breaks.
`Dense.johnson_projection` preserves the matrix or failure and the original
`work` field. The example above keeps `work = 25` and adds this object.

```json
{
  "details": {
    "edgeVisits": 0, "tableWrites": 5, "targetProbes": 25,
    "minimumComparisons": 6, "removalTests": 6, "restorations": 0,
    "total": 42
  }
}
```

The first settlement uses the supplied source. Each later settlement
compares the first pending label with all remaining candidates, then removes
the winner by scanning from the front. Ties favor the first candidate.
For `k` sources, the queue makes exactly `k · choose(n−1, 2)` distance
comparisons, at most `k · choose(n+1, 2)` removal tests including the
source, and `k n²` target probes. Each input arc incurs one table write.

* `Dense.dijkstra_correct` proves shortest distances, checker success and
  `total ≤ m + 2n²` for nonnegative weights.
* `Dense.johnson_correct` proves the cycle decision and matrix specification.
  The augmented Bellman–Ford pass always charges `(n+1)(n+m)` edge visits.
  On success the table, queues and restored output cells add at most
  `m + 2n³ + n²` operations. On failure all five other counters are zero.

The counters measure logical operations. They exclude blank-table
initialization, the implementation of vector updates, list lookups inside
the input weight callback or Bellman–Ford, route and frame copying,
allocation, integer bit costs, validation and JSON processing.

## Compare the results

The [comparison theorems](../../src/CLRSLean/Experiments/Traversal/Compare.lean)
establish identical shortest distances for Dijkstra and Bellman–Ford on
nonnegative inputs. Johnson agrees with [Floyd–Warshall](traversal.md)
on all signed networks, including the decision to report a negative cycle.
Prim and Kruskal produce the same optimal weight on connected inputs.
The reader presents Prim in growth order and Kruskal in input-ID order
after selection. For Kruskal it instantiates the proven inequality
`α(n) ≤ n + 2` to obtain a computable upper bound in the replay.

## Reproduce the checks

```sh
lake build CLRSLean.Audit.Axioms
lake env lean tests/ExperimentsGraph.lean
python3 scripts/test_run_graph.py
```

The [Lean tests](../../tests/ExperimentsGraph.lean) check theorem
dependencies, reject altered distances and parent cycles, and cross-check
all three shortest-path algorithms on all 729 loopless directed graphs on
three labeled vertices with each possible arc absent, zero or weight two.
The [CLI tests](../../scripts/test_run_graph.py) exercise valid and
malformed requests and compare the JSON results with the expected answers.
