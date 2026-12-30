# Exact rational experiments

[The Lean definitions](../../src/CLRSLean/Experiments/Objectives.lean)
support two different interpretations of a rational observation. Each
experiment has a mathematical specification and small
[executable regressions](../../tests/ExperimentObjectives.lean).

## Lloyd iterations in §33.1

Start with points 1, 1 and 0, centers 0 and 2, and every point assigned to
the second center. The initial squared error is 6. Both copies of 1 tie
in the first assignment and go to the lower-index center. The new centers
become 2/3 and 0 under the chapter's empty-cluster rule. In the second
iteration the point 0 moves to the second center.

| Completed iterations | Assigned centers by index | Sum of squared distances |
| ---: | --- | ---: |
| 0 | 1, 1, 1 | 6 |
| 1 | 0, 0, 0 | 2/3 |
| 2 | 0, 0, 1 | 0 |
| 3 | 0, 0, 1 | 0 |

`Lloyd.snapshots_eq` relates every state of one pass over the history to
the chapter's independent prefix runs. `Lloyd.objective_embed` identifies
the rational objective with the real squared-distance sum.
`Lloyd.history_nonincreasing` compares every earlier and later pair,
including ties. The horizon is fixed by the caller. The result makes no
claim about strict descent, global optimality, termination at a fixed point
or arithmetic work.

The [measured version](../../src/CLRSLean/Experiments/Lloyd.lean)
has a separate theorem `Lloyd.cost`. Over `m` rounds on `n` points
and `k` centers, the run charges `mnk` distances, `mkn` membership
tests and `mk` means. The count excludes minimizer comparisons, internal
sums and bit complexity. The [reader input](inputs.md) initializes all
assignments to the first center, so the same coordinates start with error
2 and then follow the last three rows above.

## Selection in §9.2

For the median of 1, 2 and 3, condition on the first pivot position.
The expected comparison counts are 21/2, 5 and 17/2. All three positions
have probability 1/3, so the mean is 8. The middle pivot completes the
search immediately. Averaging terminal leaves equally would give this
branch too little probability.

`Selection.meanComparisons_eq_expectation` equates the rational table
average to the sum over completed traces weighted by the product of
their draw probabilities. `Selection.meanComparisons_le` transfers the
chapter's upper bound of eight comparisons per input element **in
expectation**. Evaluating the table explores every branch, so it is useful
on small examples. The bound applies to randomized selection under fresh
uniform draws. It excludes the cost of exact enumeration.

## Try the examples

Build the module with `lake build CLRSLean.Experiments.Objectives`.
The following expressions run in a Lean file with that module imported.

```lean
import CLRSLean.Experiments.Objectives

open CLRS.Experiments CLRS.KMeans

def initial : Clustering 3 2 ℚ := ⟨fun _ => 1, ![0, 2]⟩
#eval Lloyd.history ![1, 1, 0] (by decide) initial 3
#eval Selection.comparisonBranches 1 [1, 2, 3]
#eval Selection.meanComparisons 1 [1, 2, 3]
```
