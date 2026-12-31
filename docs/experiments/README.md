# CLRS-Lean 2.2 algorithm experiments

Start with a question. If two pivot schedules return the same order
statistic, how much work did each one do? The randomized selection replay
uses the input `[9, 2, 4, 2, 1]` and zero-based rank 1. Both runs return 2.
One makes 13 binary comparisons and the other makes 21. The page shows
the recorded draws, the applicable bound and its Lean source together.

Open **Explore experiments** on the cover to filter by title, section or evidence.
A replay link in a section also works in the continuous chapter view.
Select a case, advance one step at a time, and copy the resulting URL
to resume at that step. With scripting disabled, read the cases and
frames in document order. The browser displays a fixed Lean export.

## Run your own input

From the repository root, build the experiment library and choose one
of six local runners. Each accepts a JSON object on standard input.

```sh
lake build CLRSLean.Experiments
echo '{"algorithm":"randomized-select","values":[9,2,4,2,1],"rank":1,"schedule":"first"}' \
  | lake env lean --run scripts/run_experiment.lean
echo '{"algorithm":"dijkstra","n":4,"source":0,"edges":[[0,1,8],[0,2,2],[2,1,1]]}' \
  | lake env lean --run scripts/run_graph.lean
```

Change `first` to `varied` to reproduce the second comparison count.
In the graph, vertex 1 improves from 8 to 3 via vertex 2. Vertex 3
remains unreachable. The [example requests](commands.json) reproduce
each of the 35 local modes. Open **Run your own input in Lean** on a
supported page for the exact command. All 60 entries accept typed inputs in Lean.

| Runner in `scripts/` | Modes | Input guide |
| --- | ---: | --- |
| `run_experiment.lean` | 15 | [Sorting, selection, data structures, optimization and Lloyd iteration](inputs.md) |
| `run_graph.lean` | 5 | [Integer shortest paths and spanning trees](graphs.md) |
| `run_traversal.lean` | 6 | [Directed traversals, DAG paths and Floyd–Warshall](traversal.md) |
| `run_flow.lean` | 3 | [Max flow, matching and assignment](flow.md) |
| `run_strings.lean` | 2 | [Naive search and KMP](strings.md) |
| `run_matrix.lean` | 4 | [Multiplication, LUP and inversion](matrix.md) |

## What the counts mean

The [catalog](algorithms.csv) lists 60 distinct Lean entry points drawn
from 58 sections of 25 chapters. It includes existing chapter code and
new implementations. Each row identifies a regression file, theorem,
assumptions and exclusions. The three levels below are nested.

| Level | Minimum | Current | Evidence |
| --- | ---: | ---: | --- |
| L4 | 60 | 60 | A compiled definition, a correctness theorem referring to it and a concrete execution test |
| L5 | 60 | 60 | L4 plus a theorem about work on that entry and an explicit accounting unit |
| L6 | 30 | 30 | L5 plus a reader replay with multiple inputs, observations and a proved numerical comparison for each case |

The 30 replays contain 88 inputs and 361 frames. The reader identifies
six projections with a theorem about the underlying data. The other
24 replays use explanatory summaries of inputs, intermediate observations
or results. Formatting, narrative labels and controls are tested software.
A measurement covers the stated operations on the full run. It excludes
machine time and any work listed under limitations.

The [section audit](sections.md) answers a different question. It picks
one representative contract in each of 133 theorem-bearing printed sections
and two local supplements,
classifying 74 as executable, 30 as models and 31 as theorem statements.
The two expository sections of Chapter 1 bring the [project ledger](../audits/printed-coverage.md)
to 137 rows. Section counts follow the edition map, independent of how
the reader groups material on a page. The existing inventory of 1,689
selected declarations has its own [scope](../scope.md).

The [union-find experiment](../../src/CLRSLean/Experiments/ForestWork.lean)
counts parent edges in the recursion that compresses each path. The
section contract still checks the original reference calculation.
`Fused.execute_spec` proves agreement on array state, total charges and the
sequence of replies after erasing the reference model's rank budget.
`Fused.execute_bound` transfers the inverse-Ackermann estimate from singleton
initialization. Allocation and array copying remain outside the cost unit.

## When should two results agree?

The [related theorems](relations.csv) appear alongside the implementation
on the relevant pages. Expand **Agreement** for the proof and links to
the other methods. Comparing a distance, cardinality or weight allows
different optimal witnesses. Even on identical inputs the work units may differ.

| Inputs | Common result | Regression |
| --- | --- | --- |
| Nonnegative network, fixed source | Dijkstra and Bellman–Ford distances | [Integer graphs](../../tests/ExperimentsGraph.lean) |
| Signed network | Johnson and Floyd–Warshall matrices, or rejection of a negative cycle | [Traversal](../../tests/ExperimentTraversal.lean) |
| Connected undirected graph with ties | Prim and Kruskal total weight | [Traversal](../../tests/ExperimentTraversal.lean) |
| Bipartite graph | Exhaustive matching size and integral flow value | [Flow](../../tests/ExperimentFlow.lean) |
| Text and pattern, positive hash modulus | All five ordered lists of matching positions | [Search](../../tests/ExperimentStrings.lean) |
| Two integer squares of the same size | Classical and Strassen products after cropping | [Matrices](../../tests/ExperimentMatrix.lean) |
| Natural keys, valid rank and a draw schedule | Deterministic and randomized selection values | [Operations](../../tests/ExperimentOperations.lean) |

### Checking a witness

The shortest-path checker inspects links and edge inequalities. The three
new checkers inspect a flow and cut, a matching and cover, or an assignment
and dual labels. **Soundness** explains why accepting the witness proves
the result. **Acceptance** shows that the named solver supplies such a
witness. The graph and flow tests also submit deliberately damaged witnesses.
The [flow guide](flow.md) specifies the integrality and shape assumptions.

### Interpreting the evidence

- The [operation tests](../../tests/ExperimentOperations.lean) cover queue wraparound,
  rejected commands, ordered-tree lookup and transplant deletion, heap repair
  and the six choice schedules on three positions. Lookup charges at most
  twice the height in key comparisons. Deletion counts successor visits,
  key tests, splices and rebuilt frames with a bound of `3h + 5`.
- A position schedule in [Fisher–Yates](../../src/CLRSLean/Experiments/Comparisons.lean)
  costs exactly one placement per position, including the last forced choice.
  Uniform schedules imply uniform permutations. Random generation and moving
  array elements are outside this count.
- [Dictionary updates](updates.md) compare three responses to the same command
  stream. [Lloyd iteration](objectives.md) separates the objective from the
  costs of distance evaluation and center aggregation.
- A fixed schedule for randomized selection has a comparison bound of
  `n(n + 1)`. The `8n` bound belongs to the expectation over fresh uniform
  positions. A particular schedule can differ from the expectation.
- Integer Dijkstra charges exactly `n²` dense target probes. The separate
  chapter implementation with a tournament queue has its own model.
  The graph guide lists costs that the counters exclude.
- The [graph frame theorems](../../src/CLRSLean/Experiments/Graph/Frames.lean)
  relate Dijkstra and Bellman–Ford snapshots to their runs. Other pages
  can show summaries of inputs, subproblems or final results. Lean checks
  mathematical claims about the implementations. Tests cover the JSON
  adapters, prose, diagrams, source extraction and browser controls.
- The 729-graph test compares the three shortest-path implementations
  on every loop-free three-vertex graph with arcs absent or weighted 0
  or 2. Negative edges and malformed inputs have separate tests.
  The general theorems state their assumptions independently of the examples.

## Reproduce and extend

```sh
python3 scripts/check_repository.py
lake build CLRSLean CLRSLean.Experiments
python3 scripts/check_experiments.py --lean
python3 scripts/check_v1_trust_gate.py --all-theorems
```

The experiment library has a separate import root so the chapter order
and the reader's compiled module set stay stable. The fast repository
checks inspect metadata, regressions and source digests. The Lean check
compiles aliases, verifies that each listed theorem type mentions its
entry point and obtains declaration ranges from the environment.
It compares the exported [declarations](declarations.json) and
[replays](replays.json) byte for byte and runs the standalone experiment
tests, all six CLI suites and the 35 reader command examples. A matching name alone cannot establish what the theorem says.
Review the displayed statement and its scope when changing a row.

To extend the catalog, add a typed input example and axiom checks in
`tests/Experiment*.lean`, import the relevant module in
[the experiment root](../../src/CLRSLean/Experiments.lean) and add a row
to the catalog. For a replay, include contrasting cases in `Replay.labs`.
Record any comparison, checker or state theorem in `relations.csv`.
Add runnable input examples to `commands.json`.
Run `python3 scripts/check_experiments.py --write` to regenerate both
JSON files, inspect their diff and run the checks above again.

Follow [the local preview instructions](../site-architecture.md#local-preview)
to assemble the book. With the preview running and Playwright installed,
check the catalog, links, source excerpts, case controls and frame contents.

```sh
python3 scripts/smoke_experiments.py --base-url http://127.0.0.1:8000/
```
