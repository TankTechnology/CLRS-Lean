# Run the reader experiments on local inputs

The [local runner](../../scripts/run_experiment.lean) reads one JSON object
from standard input. It calls the Lean sample constructors used by the
reader and prints one JSON result. No web server is involved.

From the repository root, build the dependencies once.

```sh
lake build CLRSLean.Experiments
```

For example, compare the fixed pivot schedules on the same list.

```sh
echo '{"algorithm":"randomized-select","values":[9,2,4,2,1],"rank":1,"schedule":"first"}' \
  | lake env lean --run scripts/run_experiment.lean
echo '{"algorithm":"randomized-select","values":[9,2,4,2,1],"rank":1,"schedule":"varied"}' \
  | lake env lean --run scripts/run_experiment.lean
```

Both runs return the second-smallest element, 2. The first inspects 9 keys
and makes 13 binary comparisons. The second inspects 14 keys and makes 21
comparisons. Each schedule chooses an offset in the current subproblem.
`first` always uses zero. `varied` uses the zero-based draw number modulo
the number of available positions. The comparison bound is for a fixed
path. The [separate expectation experiment](objectives.md) averages over
fresh uniform draws.

## Input fields

The `algorithm` field contains one of the IDs below. Add exactly the
fields shown in the second column.

| Algorithm ID | Additional fields | Interpretation |
| --- | --- | --- |
| `insertion-sort`, `merge-sort`, `heap-sort` | `values` | Natural keys in input order |
| `quick-sort` | `values`, `schedule` | Whole array, with `first` or `varied` pivots |
| `quick-sort` | `values`, `schedule`, `words` | Set `schedule` to `tape` for fixed-width input words |
| `counting-sort` | `values`, `maxKey` | Every key must be at most `maxKey`, which is at most 63 |
| `select` | `values`, `rank` | Deterministic selection by zero-based rank |
| `randomized-select` | `values`, `rank`, `schedule` | Zero-based rank with `first` or `varied` pivots |
| `lcs` | `left`, `right` | Two lists of symbols represented by natural numbers |
| `rod-cutting` | `values` | Prices for lengths 1 through the length of the input list |
| `offline-cache` | `values` | Page requests, starting empty with capacity two |
| `btree-search` | `key` | Query key for the example with root 5 and leaves 2 and 7 |
| `stack` | `commands` | `["push",x]`, `["pop"]`, `["multipop",n]` |
| `priority-queue` | `commands` | `["insert",x]`, `["maximum"]`, `["extract"]`, `["increase",i,x]`, `["delete",i]` with zero-based indices |
| `dictionary` | `commands`, `hash` | `["insert",x]`, `["erase",x]`, `["contains",x]`. Use `collision` or `parity` for `hash` |
| `kmeans` | `points`, `centers`, `iterations` | Exact one-dimensional rational points and centers, with 0–32 iterations |

For an operation stream, supply an array of command arrays. All structures
start empty. The [three dictionary implementations](updates.md) share one
input history. The B-tree has minimum degree two. The hash table either
places all keys in the same bucket or routes by parity.

```sh
echo '{"algorithm":"dictionary","hash":"collision","commands":[["insert",4],["insert",8],["erase",4],["contains",8],["contains",4]]}' \
  | lake env lean --run scripts/run_experiment.lean
```

The command limit is 32. The lists `values`, `left` and `right` may each
contain up to 64 entries. Except for tape words and coordinate numerators, use unsigned decimal integers
at most 1,000,000, without exponents. Use a single UTF-8 object of up to
4,096 bytes including whitespace. Up to three levels of nesting are
accepted, counting the outer object. These bounds keep trace generation
small. They do not restrict the general Lean theorems.

## Replay a finite random tape

For three keys, supply three-bit words. The sampler keeps values 0 through
5, rejects 6 and 7, and reserves two accepted words before sorting.

```sh
echo '{"algorithm":"quick-sort","values":[1,2,3],"schedule":"tape","words":[7,0,6,5]}' \
  | lake env lean --run scripts/run_experiment.lean
```

The first pivot uses offset `0 mod 3 = 0`. The next uses `5 mod 2 = 1`.
The run makes three key comparisons and five swaps. Using `[1,5]` selects
the median first and finishes in two comparisons with one unused word.
The frames show the pivots actually used.

For `n` keys, let `M` be the least common multiple of 1 through `n`,
using 1 for the empty array. Each raw word must be a natural number below
the smallest power of two at least `M`. The runner accepts up to 256 words,
subject to the total request size. It discards values at least `M` and
requires `max(n−1, 0)` accepted words. A shorter reserve returns an input
error even if a lucky pivot could finish early. This keeps the chance of
admission independent of the pivot choices.

In [QuickTape](../../src/CLRSLean/Experiments/QuickTape.lean),
`sample_correct` certifies every successful result and bounds its pivot
count. `sample_erase` recovers Chapter 7's indexed result, the comparison
and swap counters, and every draw in the corresponding replay.
`conditional_mean` proves that, for equally likely raw tapes of a
fixed sufficient length, the average of any result statistic over admitted
tapes agrees with Chapter 7's fresh uniform pivot model. This assumption
concerns the supplied words. The runner does not generate randomness.
The comparison counter excludes the cost of preparing the reserve.

The [finite regression](../../tests/ExperimentsQuickTape.lean) checks
all 64 two-word tapes on `[1,2,3]`. The 36 admitted tapes average `8/3`
comparisons. Taking every raw word modulo the pivot arity would skew the
mean to `21/8`.

## Exact clustering inputs

Supply up to 64 points and 1–16 centers. A coordinate is a pair
`[numerator,denominator]` with absolute numerator at most 1,000,000 and
a positive denominator at most 1,000,000. Every point starts assigned to
center zero. Empty clusters receive center zero as a coordinate.
A tie goes to the lowest minimizing index.

```sh
echo '{"algorithm":"kmeans","points":[[1,1],[1,1],[0,1]],"centers":[[0,1],[2,1]],"iterations":3}' \
  | lake env lean --run scripts/run_experiment.lean
```

The squared errors are `[2, 2/3, 0, 0]`. The three rounds perform 18
distance evaluations, 18 membership tests and 6 mean computations.

## Output and verification

On success the process exits with code 0. The object contains
`status: "ok"`, `algorithm` and `sample`. The latter contains the
human-readable `input` and `output`, a list of `frames` and a `metric`.
Each frame has a label, cells and an explanatory note. The metric reports
`count`, `unit`, `limit`, `formula` and `exact`. The count is measured on
the execution. A true `exact` means the formula gives an equality. Otherwise
the limit is a proved upper bound which may also happen to be tight.

An out-of-range selection rank returns a sample with no such rank.
A rejected priority-queue command appears in the trace. Malformed requests
instead exit with code 2 and report `status: "invalid"` and an `error`.

The Lean theorems cover the algorithm semantics and stated counters.
The JSON parser, presentation text, trace rendering, and process runtime
are outside those models. Run the [integration tests](../../scripts/test_run_experiment.py)
with `python3 scripts/test_run_experiment.py` after building the modules.
For graph algorithms, use the separate [graph runner](../../scripts/run_graph.lean).
