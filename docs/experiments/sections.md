# Section execution audit

[The section ledger](sections.csv) follows 135 printed sections plus two
[local supplements](../audits/printed-coverage.md) in Chapter 24. The 133
theorem-bearing printed sections and both supplements each have a representative [proof contract](../literate/proof-contracts.csv).
The contract ID identifies the exact statement, model and regression. Its
assumptions and cost notes are repeated in the ledger so readers can filter
one file. A change to either field requires a fresh review of that row.
The two introductory sections have no contract. Ten additional online topics have
their own [inventory](../clrs-online-material.csv).

| Mode | Sections | What the evidence supports |
| --- | ---: | --- |
| `executable` | 74 | A named data definition appears in the contract theorem type and Lean can compile an ordinary alias for it. Callers must still supply the required inputs and any executable operations. |
| `model` | 30 | A named definition occurs in a mathematical execution model. Evaluation on concrete inputs is outside the reviewed guarantee. |
| `theorem` | 31 | The chosen contract studies a relation, estimate or logical implication. No execution entry is attributed to it. |
| `prose` | 2 | Chapter 1 introduces the subject without theorem or execution claims. |

These are **ledger counts**. Printed sections alone give 74 executable,
29 model, 30 theorem and two expository representatives. Sections 16.1 and 16.2 study two properties
of one stack machine. Section 21.2 covers two algorithms and uses Prim as
its representative. A section may contain other executable definitions
or support a separate implementation in the experiments. The ledger does
not assign a maturity level to a whole section.

## Reading an entry

In §9.3 the `measured-select` contract relates the result at a valid
zero-based rank to its rank certificate and bounds binary comparisons by
60 times the input length. This excludes list traversal. The
[regression](../../tests/Chapter_09_CountedSelection.lean) also checks a
rank outside the valid range, where the success theorem does not apply.

In §22.3 the `sparse-dijkstra-budget` entry is the real-weight model.
Its work bound needs certified adjacency data. Interpreting the distances
as shortest paths requires nonnegative weights. An integer implementation
has its own execution and proof obligations. Linking it to this section
leaves the original model's assumptions intact.

## Recheck the evidence

```sh
python3 scripts/check_experiment_sections.py
python3 scripts/test_check_experiment_sections.py
lake build CLRSLean.FourthEdition
python3 scripts/check_experiment_sections.py --lean
```

The metadata check compares section order, titles, theorem coverage,
contract ownership and the copied fields. The contract loader checks
typed trust examples and regression references. The Lean pass resolves every
theorem, checks that each named entry returns data and occurs in the
elaborated theorem type, and compiles aliases for executable entries.
This last step catches dependencies on noncomputable definitions even
when source inspection suggests a definition may run. A mention can be
in a hypothesis. Reviewing what the theorem actually proves, choosing
valid concrete data and exercising boundary cases remain separate tasks.
The [scope](../scope.md) explains the limits of the selected inventory.
