# Flow, matching and assignment

An optimum is often easier to verify than to find. Each experiment returns
a solution and a second object that proves its value. The checker reads
only those objects and the input. It can accept any optimal solution with
a valid witness, even when several answers tie.

## Run all three examples

Build the [Lean library](../../src/CLRSLean/Experiments/Flow.lean) and
pass a single JSON object or a batch to the [runner](../../scripts/run_flow.lean).

```sh
lake build CLRSLean.Experiments.Flow CLRSLean.Experiments.JsonInput
lake env lean --run scripts/run_flow.lean <<'JSON'
[
  {"algorithm":"edmonds-karp","n":4,"source":0,"sink":3,
   "edges":[[0,1,3],[0,2,2],[1,2,1],[1,3,2],[2,3,3]]},
  {"algorithm":"matching","left":2,"right":2,"edges":[[0,0],[0,1],[1,0]]},
  {"algorithm":"hungarian","costs":[[4,1,3],[2,0,5],[3,2,2]]}
]
JSON
```

Successful results contain `status = ok`, `checked = true`, the counters
`work` and `limit`, and their `unit`. An invalid request returns
`status = invalid` with an error message. The process exits with code 2 if
any request fails. All indices start at zero.

| Mode | Input accepted by the runner | Value in the example | Witness in the example |
| --- | --- | ---: | --- |
| `edmonds-karp` | 2–10 vertices, distinct terminals, up to 64 directed arcs `[from,to,capacity]` with distinct endpoints and capacities from 0 to 1,000,000 | 5 | Source side `[0]` has capacity 3 + 2 |
| `matching` | At most 12 vertices across both sides, up to 64 edges `[leftIndex,rightIndex]` | 2 | Both left vertices cover all three edges |
| `hungarian` | Square matrix of signed integer costs, up to 10 rows | 5 | Row labels `[3,2,2]` and column labels `[0,-2,0]` sum to 5 |

The runner adds parallel capacities, permits arcs in opposite directions
and ignores duplicate matching edges. Empty sides and the empty square
matrix are valid. Input is limited to 32 requests, 64 KiB in total, eight
levels of nesting and integers of at most 32 digits without exponents.
The Lean theorems have no such size limits.

## Read the witnesses

### Maximum flow and minimum cut · §24.2

The example sends two units along 0 → 1 → 3 and two along 0 → 2 → 3.
The final unit travels along 0 → 1 → 2 → 3. No flow can send more than
five units across the cut leaving vertex 0.

The `flow` matrix records signed net flow. A negative entry means net
flow in the opposite direction. The [search](../../src/CLRSLean/Experiments/Flow/Search.lean)
expands one breadth-first layer at a time. Each route comes with a proof
that it is a shortest residual path. The [solver](../../src/CLRSLean/Experiments/Flow/EdmondsKarp.lean)
pushes its integer bottleneck, increasing the value by at least one.
When the reachable set stops growing, it gives the source side of a cut.

[EK.check](../../src/CLRSLean/Experiments/Flow/Network.lean) verifies
skew symmetry, capacity bounds, flow conservation away from the terminals,
terminal separation and saturation across the cut. `check_sound` proves
that the value equals the cut capacity and bounds every real-valued
feasible flow in the chapter model. A disconnected sink can have optimum
zero.

### Maximum matching and minimum vertex cover · §24.3

The example pairs left vertex 0 with right vertex 1, leaving right vertex
0 available for left vertex 1. Both left vertices together cover every
edge. Any matching needs a distinct cover vertex for each selected edge.

The [matching solver](../../src/CLRSLean/Experiments/Flow/Matching.lean)
uses the chapter's unit-capacity network. It reads matched pairs from
unit flows between the parts and extracts a cover from crossing arcs.
`Bipartite.check` verifies that the selected edges belong to the input,
their endpoints are disjoint, every input edge meets the cover, and both
sets have equal cardinality. `Bipartite.direct_agrees` also proves that
exhaustive search over edge subsets, the selected matching and the
integral flow all have the same optimum. The runner skips the exponential
search.

### Minimum-cost assignment and dual labels · §25.3

For any row and column, the two labels must sum to at most the cost of
that entry. The example selects `[[0,1],[1,0],[2,2]]` with costs 1, 2 and
2. Each selected pair meets its inequality with equality. Summing the
inequalities for any other perfect assignment uses each label once, so
its cost is at least five.

The [Hungarian solver](../../src/CLRSLean/Experiments/Flow/Hungarian.lean)
starts from row minima and zero column labels. It maintains an
[alternating tree](../../src/CLRSLean/Experiments/Flow/Tree.lean) and
[minimum slacks](../../src/CLRSLean/Experiments/Flow/Slack.lean), chooses
a minimum-slack column, and adjusts labels. A matched column extends the
tree. A free column ends the phase with one more matched row.
[Assignment.check](../../src/CLRSLean/Experiments/Flow/Assignment.lean)
checks a perfect matching, feasible labels and tightness on every matched
edge. Its soundness theorem gives optimality and equality of the primal
and dual objectives.

## Interpret the work counters

| Mode | Counted operation | Proven upper bound | Example |
| --- | --- | --- | ---: |
| Edmonds–Karp | Logical residual tests in reached-set expansion | `(C + 1) n³` for total outgoing source capacity `C` | 60 / 384 |
| Matching | Same tests in the unit network with two extra vertices | `(left + 1) (left + right + 2)³` | 150 / 648 |
| Hungarian | Active columns inspected in minimum-slack scans | `n³` for `n` rows | 11 / 27 |
| Hungarian, expanded Lean count | Scans, slack table operations, label targets, partner probes and matching edits | `7 n³ + 3 n²` | 38 / 216 |

The Edmonds–Karp runner displays the capacity-based limit. A
[second theorem](../../src/CLRSLean/Experiments/Flow/Bounds.lean),
`edmondsKarp_sparse_work`, gives a capacity-independent bound for the
same execution. It connects each successful search to the chapter's
critical-edge analysis. With `m` positive-capacity arcs, the solver makes
at most `2 m n` augmentations and charges at most `(2 m n + 1) n³`
residual tests. Either bound can be tighter on a particular input.

A dense expansion charges one test for each reached vertex paired with
each possible destination. A search takes at most `n` expansions. The
bound includes the last search for a cut. Route reconstruction, flow
updates, network construction and decoding are separate. All counts exclude certificate checks, representation overhead and rendering.

The Hungarian runner reports minimum-slack scans across at most `n²`
pivots. In Lean, `hungarian_operation_bound` adds the fields of
`result.charges` to that same scan count. For the example above, the
solver seeds 9 slack entries, tests 3 entries for retention, refreshes
2 survivors, targets 6 labels, probes 4 matching edges and inserts 3
edges. Those 27 operations plus 11 scans give 38.

The [measured partner searches and edits](../../src/CLRSLean/Experiments/Flow/HungarianOperations.lean)
use the same edge list throughout a phase. A partner search tests one
endpoint per visited edge and stops on a match. The input
`[[0,1],[0,9]]` forces reassignment. Its second phase follows a reverse
link, erases one edge and inserts two. A label target counts one vertex
in either shifted set even when the shift is zero. These are logical
targets of a functional update. The bound excludes the evaluation cost of
label functions, initial row minima, root selection and sorting.

## Reproduce the checks

```sh
lake build CLRSLean.Audit.Axioms
lake env lean tests/ExperimentFlow.lean
python3 scripts/test_run_flow.py
```

The [Lean tests](../../tests/ExperimentFlow.lean) audit theorems, reject
corrupted witnesses and compare all 64 graphs on two left and three
right vertices. The [runner tests](../../scripts/test_run_flow.py) replay
residual paths, compare small assignments against permutations and check
invalid inputs. The reader examples include a cancellation along a reverse
arc, a zero-capacity bottleneck, ties and negative costs.
