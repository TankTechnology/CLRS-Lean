# One command stream, three set implementations

[Updates.lean](../../src/CLRSLean/Experiments/Updates.lean) runs the same list
of insertions, deletions and membership queries on a chained hash table, a
red-black tree and a B-tree. The specification is a finite set of natural
numbers. Updates return `none`. Every query returns `some true` or
`some false`, including queries after unsuccessful deletions.

In the namespace `CLRS.Experiments.Updates`, the theorem `same_replies`
proves equality of all replies from empty for every command list, every hash
function into a finite bucket range and every B-tree minimum degree at least two.
The following experiment puts all keys in the same bucket.

```lean
import CLRSLean.Experiments.Updates
open CLRS.Experiments.Updates

def ops : List Command :=
  [.insert 4, .insert 8, .insert 4, .erase 4, .contains 4, .contains 8]

#eval (run (Chain.step (fun _ => (0 : Fin 2))) Chain.empty ops).replies
#eval (run RedBlack.step .empty ops).replies
#eval (run (Pages.step 2) (.node [] []) ops).replies
```

All three return `[none, none, none, none, some false, some true]`.
The hash table admits duplicate physical entries and removes all copies on
deletion. The red-black tree maintains unique keys. The B-tree performs a
binary search before inserting and skips an existing key. Its page count
includes these searches. The three representations can differ throughout
the run.

## What the proof tracks

`run_correct` composes the three implementations' respective `step_correct`
theorems. Applied to any prefix, it proves agreement with the specification,
preservation of the representation invariant, one charge per command and an
upper bound on their sum. Each term of the sum uses the actual state just
before that command. The invariants ensure bucket placement, red-black shape
and search order, or B-tree occupancy, order, uniform leaf depth and uniqueness.

For an initially empty state and a history of length `n`, the following bounds
require no examination of intermediate states. All logs are rounded down.

| Theorem | Maximum total charge | Unit |
| --- | --- | --- |
| `Chain.run_bound` | `n(n + 1)/2` | One bucket access per command plus one per scanned cell |
| `RedBlack.run_bound` | `n(4 log₂(n + 1) + 2)` | Recorded update steps and internal nodes visited during queries |
| `Pages.run_bound` | `8n(log_d(⌊(n + 1)/2⌋) + 3)` | Logical page reads and writes at minimum degree `d` |

The [regression](../../tests/ExperimentUpdates.lean) checks a 15-command
history with a deletion from empty, a split, duplicate insertion and removal
of every key. It records 32 bucket and cell accesses, 47 tree steps and
56 logical page operations. These different units cannot rank the
implementations by elapsed time. The proofs exclude hash computation,
functional storage overhead, allocation, pointer writes, physical disk
latency and recording the trace.

## Inspect the repairs

[UpdateWork.lean](../../src/CLRSLean/Experiments/UpdateWork.lean) gives two
additional views of the same command stream.

```lean
import CLRSLean.Experiments.UpdateWork
open CLRS.Experiments.Updates

def edits : List Command :=
  [.insert 4, .insert 2, .insert 6, .insert 8, .insert 4, .erase 4, .erase 6]

#eval (run RedBlack.buildStep .empty edits).charges
#eval Pages.logActions 2 (.node [] []) edits
```

The [red-black refinement](../../src/CLRSLean/Experiments/UpdateWork/RedBlack.lean)
counts each construction of a functional tree node. A left insertion repair
builds one node when it simply reattaches the children and three when it
resolves a red-red conflict. The deletion code includes the successor walk,
nested balancing, intermediate recoloring and final repaint. Queries construct
zero nodes. `RedBlack.constructor_bound` proves that any starting tree yields
the same final tree and replies as the original run, with at most three times
its step count in node constructions across the stream. The 15-command
regression builds 25 nodes. Storage reuse by a compiler can change the
number of physical allocations.

The [B-tree trace](../../src/CLRSLean/Experiments/UpdateWork/Pages.lean)
distinguishes splits, descents, sibling borrowing, merges, replacement-key
walks and root contraction. Each trace starts at the root. Its first deletion
event includes the root pointer write determined after the recursive update.
For each command, `Pages.actions_spec` recovers the page charge from the
events. The 15-command regression records 38 reads, 17 writes and one helper
read. Its four structural repairs are a root split, a successor replacement,
a merge and a root contraction. `Pages.action_bound` limits the number of
repairs to half the page budget above. This applies to the dictionary's
`deleteRootIO` backend. The standalone fused deletion uses a separate traversal.

## Reproduce locally

```sh
lake build CLRSLean.Experiments.Dictionary CLRSLean.Experiments.UpdateWork CLRSLean.Audit.Axioms
lake env lean tests/ExperimentUpdates.lean
```
