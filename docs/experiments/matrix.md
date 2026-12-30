# Integer products and exact rational solves

The [matrix experiments](../../src/CLRSLean/Experiments/Matrix.lean)
connect the Chapter 4 block recursions to ordinary square matrices and
the Chapter 28 decomposition to an exact solution or a singularity report.
The [runner](../../scripts/run_matrix.lean) takes one JSON object with
integer entries. A matrix is a list of equal-length rows with one entry per
row in each column. The empty list represents a zero-by-zero matrix.

## Try four inputs

```sh
lake build CLRSLean.Experiments.Matrix CLRSLean.Experiments.JsonInput
echo '{"algorithm":"classical-product","a":[[1,2],[3,4]],"b":[[2,1],[1,0]]}' \
  | lake env lean --run scripts/run_matrix.lean
echo '{"algorithm":"strassen","a":[[1,2],[3,4]],"b":[[2,1],[1,0]]}' \
  | lake env lean --run scripts/run_matrix.lean
echo '{"algorithm":"lup","a":[[0,1],[1,0]],"b":[4,9]}' \
  | lake env lean --run scripts/run_matrix.lean
echo '{"algorithm":"inverse","a":[[2,1],[0,1]]}' \
  | lake env lean --run scripts/run_matrix.lean
```

| Algorithm | Inputs | Result in the example |
| --- | --- | --- |
| `classical-product` | Equal-size integer squares `a` and `b` | `[[4,1],[10,3]]` in 12 scalar operations |
| `strassen` | Same inputs | `[[4,1],[10,3]]` in 25 scalar operations |
| `lup` | Integer square `a` and matching vector `b` | Solution `["9","4"]` after a row swap |
| `inverse` | Integer square `a` | `[["1/2","-1/2"],["0","1"]]` |

The local adapter accepts up to four rows and integer entries of absolute
value at most 1,000,000. It uses the [common JSON reader](../../src/CLRSLean/Experiments/JsonInput.lean)
with a 65,536-byte limit and at most eight nesting levels. Decimal fractions
and exponent notation are rejected. Malformed input returns `invalid` and
exit code 2. The formal theorems hold for all square sizes. The solve and
inverse implementations use rational numbers throughout. Their CLI converts
integer inputs exactly and prints rational results as strings.

## When seven products cost more than eight

In namespace `CLRS.Experiments.Linear`, `rows_ofRows` proves that valid
square lists survive conversion to the matrix representation and back.
`products_agree` proves equality of both decoded products and of their copy
counts. A positive side n pads to side 2ᵏ for k = ⌈log₂ n⌉. The work
theorems count scalar additions, subtractions and multiplications.

| Recursion | Scalar arithmetic | Conditional entry copies |
| --- | --- | --- |
| Classical | 2 · 8ᵏ − 4ᵏ | 2 · 4ᵏ + n² |
| Strassen | 7 · 7ᵏ − 6 · 4ᵏ | 2 · 4ᵏ + n² |

An empty product bypasses padding and costs zero. Entry copies assume
materialization of two padded inputs and one cropped result. Allocation,
indexing, evaluation order and bit growth are outside the model.

For a three-by-three input, both products pad to four. The Strassen replay
groups work by recursion depth. At the root there are 72 scalar additions
or subtractions. Its seven children use another 126 and the 49 leaves
each multiply one pair. The 247 operations agree with the execution's
work. `stages_exact` proves this equality for every input. These frames
summarize arithmetic by level, independently of evaluation order. The
classical recursion uses 112 operations on the same padded shape.

## Factorization, solutions and failure

On each active column, take the first nonzero row and move it to the top.
Row indices in the trace start at zero within the current submatrix. A
column containing only zeros means singularity. For example, with
`[[1,2],[2,4]]`, elimination leaves a zero column. The algorithm returns
`singular` after eight operations even if the supplied right-hand side
admits solutions. It skips the triangular solves and makes no claim about
consistency of a singular system. This outcome has exit code 0.

The LUP replay reads the recorded pivot columns and row choices. Each
charge includes the search, elimination and any assembly done on return
from the child. `factor_valid` proves that every chosen row is nonzero in
its recorded column and that a failed search has an all-zero column.
`factor_erase` identifies the factors and cost with the original chapter
run. `factor_charges` sums the recorded charges. The final frames describe
the row permutation and solution or the skipped solves.

On success, `lup_correct` proves PA = LU and Ax = b for the returned
permutation, factors and solution. The work bound is 4n³ + 2n² pivot
tests and field operations. Inversion shares the decomposition across
all n columns of the identity. `inverse_correct` proves both products
with the inverse equal the identity, and failure is equivalent to zero
determinant. The inversion bound is 6n³. These exact-algebra counts
exclude copying, indexing, rational bit costs and output assembly. They
assume reuse of intermediate values. Floating-point conditioning and
rounding are outside the proof.

## Reproduce

[Lean tests](../../tests/ExperimentMatrix.lean) include all 256 pairs of
binary two-by-two matrices, padding, row swaps, failed pivots, fractions
and zero-dimensional inputs. [CLI checks](../../scripts/test_run_matrix.py)
compute independent products with Python rational arithmetic and reject
invalid dimensions and entry formats.

```sh
lake build CLRSLean.Audit.Axioms
lake env lean tests/ExperimentMatrix.lean
python3 scripts/test_run_matrix.py
```
