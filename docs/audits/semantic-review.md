# Reviewing the meaning of a checked theorem

A proof can be valid while the reader expects a stronger statement. For example,
a negative cycle in a disconnected component leaves distances from a given
source well defined. Bellman–Ford must accept that source. Johnson's extra
source reaches every component, so the same graph must fail. The
[single-source test](../../tests/Chapter_22_BellmanFord.lean) and the
[all-pairs test](../../tests/Chapter_23_JohnsonExecution.lean) exercise both
outcomes.

## Checks before a release

Run these commands in the project root with the pinned Lean toolchain.

```sh
python3 scripts/check_repository.py
python3 scripts/check_theorem_roles.py
python3 scripts/check_printed_sections.py
lake env python3 scripts/check_family_review.py --lean
lake build CLRSLean CLRSLean.FourthEdition.Chapter_23.Section_23_3_Johnsons_Algorithm.DijkstraCore
python3 scripts/check_v1_trust_gate.py
lake env python3 scripts/check_lean_tests.py --review --prebuilt
lake env python3 scripts/check_contract_uses.py --self-test
lake env python3 scripts/check_contract_uses.py --jobs 4 --report /tmp/clrs-contract-uses.csv
lake env python3 scripts/check_contract_uses.py --reviewed-examples --jobs 4 --report /tmp/clrs-example-uses.csv
lake env python3 scripts/check_lean_tests.py --all --prebuilt
```

The [trust gate](../../scripts/check_v1_trust_gate.py) imports every source
module for the axiom audit, checks the [selected inventory](../clrs-theorems.csv),
runs the semantic scan and elaborates each chapter test. Chapter 1 is
expository. The statement scan covers the selected theorems and additional
public declarations explicitly named by chapter trust checks. Private helper
theorems are covered by the axiom audit. A manual CI run can divide the full
standalone suite into four shards with the **full_suite** option.

To inspect individual statements after building, run

```sh
python3 scripts/check_semantics.py --report /tmp/clrs-semantics.csv
```

The report includes each name, source module, outer relation, proposition
binder count, any earlier theorem with the same type, and linked review or
regression information. A blank section on a supplemental declaration means
there is no selected inventory row or typed contract assigning one. A
proposition binder counts a hypothesis, including proof arguments. The count
alone says nothing about how strong the assumptions are.

## Checking section evidence

Run `python3 scripts/check_section_reviews.py` to reconcile the [section review ledger](../plans/whole-book-lean-quality/sections.csv) with the edition map, named declarations, chapter trust checks and typed contracts. Each theorem-bearing section records a representative claim, its scope and a test file. The [results](../plans/whole-book-lean-quality/results.md) distinguish these reviews from typed contracts and identify the expository and supplementary entries.

The [section check](../../scripts/check_section_reviews.py) compares the main-text section IDs in the edition map, selected inventory and live registry. It requires all [original](../plans/section-proof-contracts/baseline.csv) and [planned](../plans/section-proof-contracts/candidates.csv) triples of contract ID, section and declaration. Additional contracts in covered sections are welcome. A new ID in another section cannot compensate for a missing triple.

The fast repository check looks for an explicit result type in the chapter trust file and a theorem use in the regression. It strips comments, strings and inspection commands, and requires a distinguishing namespace for shared names such as `RKExecution.execute_correct` and `DFAExecution.execute_correct`. This is a lexical check.

For a release, run the [proof dependency check](../../scripts/check_contract_uses.py) above in the built Lake environment. It names each anonymous example as a private theorem in a temporary copy of its regression file. Lean elaborates the copy and reports constants from the local proof bodies. The CSV gives the original example line and a path to the fully qualified theorem, possibly via a local helper. A theorem mentioned only by an unused helper or an inspection command fails this check. The original regression files still run independently.

## Maintain the declaration reviews

Start with the [decisions](theorem-roles.csv) and the
[scope of each family](review-families.csv). Each name has a single primary
role. A contract points to its own registry ID. A dependency points to a
parent contract. An example cites a proof line and a trust entry cites a
chapter file. A signal cites the reviewed finding. A family groups statements
with the same review rationale. See the [chapter results](../plans/theorem-contract-depth/results.md)
for the difference between a classification and a tested guarantee.

The repository checker joins these rows with the selected inventory, chapter
trust targets and registry. The trust gate also runs
`lake env lean tests/Trust/RoleInventory.lean` to compare each module and type
hash with the compiled environment. Keep the fields in this ledger free of
commas so Lean can read them directly.

When a review reopens, compare the old and new statements, callers, relevant
examples and assumptions. Check the input distribution, the operations
charged, the unit and the omitted costs. For a dependency, inspect how its
parent uses it. If its independent conclusion merits a contract, register it
and add a regression. Rerun the affected tests before updating the ledger.

The review key covers the assignment, qualified name, module, type hash,
section scope and any signal note. It also includes the relevant family scope,
example or chapter file contents, or the parent contract with its assumptions,
cost, signature, scope and regression contents. A file edit can therefore
reopen several decisions. After inspecting each change, obtain the new key
with `python3 scripts/check_theorem_roles.py --show-key QUALIFIED.NAME`,
update that row's `review_hash` and rerun the checker. The key detects
changed inputs. Deciding whether the revised claim is adequate requires review.

Use `--file tests/Chapter_09_CountedSelection.lean` on the proof dependency
check for a focused run. Repeat `--file` to check multiple linked files.
`--self-test` accepts a proof using `Nat.add_comm` and rejects a reference
to `Nat.mul_comm` confined to a binder type. The separate
`--reviewed-examples` run checks the exact lines recorded under the example
role. Library paths through generated helpers are diagnostic and can change
even when a public proposition remains the same.

Reviewers should compare the hypotheses, conclusion and modeled costs with the intended claim. A path in a proof term establishes an actual reference. It cannot establish that the reference is logically necessary or that the chosen inputs test every important case.

## Interpreting the signals

The [Lean scan](../../tests/Trust/SemanticAudit.lean) introduces the outer
binders of each statement. For selected equality, equivalence, order and
asymptotic relations it checks definitional equality of the last two operands.
It also looks for repeated theorem types using Lean expression equality.
Hash collisions alone cannot produce a match. Changing binder names may
preserve an expression, while logically equivalent but syntactically different
formulations may escape detection.

| Signal or category | Question for the reviewer |
| --- | --- |
| Same type | Does the second name expose an alias or a distinct theorem? |
| Definition | Is the advertised claim simply the defining equation? |
| Interface | Does the equation describe a useful boundary case or constructor law? |
| Model | Are input counts supplied, or derived from a run? |
| Erasure | Which value remains after dropping the counter? Where is the cost bound proved? |

The [review ledger](semantic-signals.csv) records one reason per signal. Both
unreviewed and stale signals fail the scan. Inspect the declaration and its
calling code before editing the ledger. Remove an obsolete row when a statement
changes. A repeated type names its earlier theorem in inventory order. An
equal-operand row records the outer relation. Keep the reviewed reason specific
to that declaration. The scanner never regenerates approvals.

For example, `dagSSSPWork_le` compares the same expression on both sides.
It records a model budget. The separate [counted DAG execution](../../src/CLRSLean/FourthEdition/Chapter_22/Section_22_2_SSSP_In_DAGs/Counted.lean)
constructs the finish order, initializes distances and visits every outgoing
row. Its `countedDAG_work` theorem derives the total from those counters.

## Adding a claim

1. State the domain explicitly. Test at least one boundary case that would
   invalidate an overly broad version, such as tied keys or a singular input.
2. Prove the result about the returned value, including failure behavior.
   An existence theorem can be useful on its own. A claim about an execution
   needs a theorem about the program.
3. For work bounds, identify the charged operations and exclusions. Derive
   the bound from the same run or prove a refinement from the counted run.
   For expected bounds, identify the sample space and how its choices reach
   the code.
4. Add a fully qualified `#assert_axioms` and a typed example to the chapter's
   trust file. Record the preconditions, result, model, cost and regression
   filename in [proof contracts](../literate/proof-contracts.csv). The
   `--review` selection discovers linked tests and includes the fixed-step,
   finite-hiring, storage, indexed-queue and graph-language regressions.
5. Update chapter prose and both scope ledgers. Use the named inventory for
   selected results only. Run the commands above and review any new signals.

A clean scan cannot validate arbitrary prose, prove a counter models machine
time, establish that every branch is useful, or certify page-by-page agreement
with the textbook. Those judgments still require a reader.
