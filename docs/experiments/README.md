# CLRS-Lean 2.0 algorithm experiments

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

From the repository root, build the experiment library and use either
of the two local runners. Each reads one JSON object from standard input.

```sh
lake build CLRSLean.Experiments
echo '{"algorithm":"randomized-select","values":[9,2,4,2,1],"rank":1,"schedule":"first"}' \
  | lake env lean --run scripts/run_experiment.lean
echo '{"algorithm":"dijkstra","n":4,"source":0,"edges":[[0,1,8],[0,2,2],[2,1,1]]}' \
  | lake env lean --run scripts/run_graph.lean
```

Change `first` to `varied` to reproduce the second comparison count.
In the graph, vertex 1 improves from 8 to 3 via vertex 2. Vertex 3
remains unreachable. The [general input guide](inputs.md) covers 14
entries and the [graph guide](graphs.md) covers five. All 40 entries
are callable from Lean with their respective typed inputs.

## What the counts mean

The [catalog](algorithms.csv) lists 40 distinct Lean entry points drawn
from 38 sections of 18 chapters. It includes existing chapter code and
new implementations. Each row identifies a regression file, theorem,
assumptions and exclusions. The three levels below are nested.

| Level | Minimum | Current | Evidence |
| --- | ---: | ---: | --- |
| L4 | 30 | 40 | A compiled definition, a correctness theorem referring to it and a concrete execution test |
| L5 | 20 | 36 | L4 plus a theorem about work on that entry and an explicit accounting unit |
| L6 | 12 | 17 | L5 plus a reader replay with multiple inputs, observations and a proved numerical comparison for each case |

The 17 replays contain 42 inputs and 198 frames. The four L4-only entries
are circular queues, binary search tree lookup and deletion, and rational
Lloyd iteration. A declining clustering objective describes solution
quality. It gives no execution-time bound.

The [section audit](sections.md) answers a different question. It picks
one representative contract in each of 135 theorem-bearing sections,
classifying 74 as executable, 30 as models and 31 as theorem statements.
The two expository sections of Chapter 1 bring the main-text ledger to
137 rows. Section counts follow the edition map, independent of how
the reader groups material on a page. The existing inventory of 1,689
selected textbook theorems has its own [scope](../scope.md).

## Eight stages and their evidence

| Stage | Inspect | Check |
| --- | --- | --- |
| 0. Section audit | [Section ledger](sections.csv) | Match each representative to the contract, its assumptions and the compiled declaration. |
| 1. Execution and observations | [Trace](../../src/CLRSLean/Experiments/Trace.lean) and [measurement](../../src/CLRSLean/Experiments/Replay.lean) | Erasing recorded events preserves the underlying result and counters in the traced implementations. Each displayed measurement carries an equality or upper-bound proof. |
| 2. Sorting and selection | [Regression cases](../../tests/ExperimentCatalogSorting.lean) | Exercise duplicates, invalid ranks and fixed draw schedules. Check the comparison accounting for deterministic selection. |
| 3. Data structures | [Shared command streams](updates.md) | Compare three dictionary implementations on the same operations. Check every reply and account for the work in each implementation's own units. |
| 4. Graph algorithms | [Integer edge lists](graphs.md) | Run Dijkstra, Bellman–Ford, Johnson, Prim and Kruskal. Check shortest-path witnesses, unreachable vertices and the scope of negative-cycle reports. |
| 5. Randomness, dynamic programming and optimization | [Rational experiments](objectives.md) and [optimization tests](../../tests/ExperimentCatalogOptimization.lean) | Separate path bounds from expectations and algorithm work from objective values. Compare dynamic-programming cells with the counts on the same run. |
| 6. Reader | [Page generator](../../scripts/experiment_pages.py) | Inspect the 40 algorithm pages and 108 distinct definition and theorem excerpts. Frames and source remain readable without JavaScript. |
| 7. Regression checks | [Lean export checker](../../scripts/check_experiments.py) and [browser checks](../../scripts/smoke_experiments.py) | Regenerate the evidence and replay data, check the declarations, run both input suites and compare the site to the export. |

### Interpreting the evidence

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
tests. A matching name alone cannot establish what the theorem says.
Review the displayed statement and its scope when changing a row.

To extend the catalog, add a typed input example and axiom checks in
`tests/Experiment*.lean`, import the relevant module in
[the experiment root](../../src/CLRSLean/Experiments.lean) and add a row
to the catalog. For a replay, include contrasting cases in `Replay.labs`.
Run `python3 scripts/check_experiments.py --write` to regenerate both
JSON files, inspect their diff and run the checks above again.

Follow [the local preview instructions](../site-architecture.md#local-preview)
to assemble the book. With the preview running and Playwright installed,
check the catalog, links, source excerpts, case controls and frame contents.

```sh
python3 scripts/smoke_experiments.py --base-url http://127.0.0.1:8000/
```
