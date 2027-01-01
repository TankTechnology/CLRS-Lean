# Which results need their own proof contract?

Give every selected theorem an explicit review decision. Reserve a full contract
for a claim a reader or a downstream algorithm can rely on independently. The
first proposed expansion contains **140 declarations in 82 sections**. A second
workstream tackles **34 proof goals** that would change what the library can
certify. A new test alone cannot establish any of those goals.

This is a planning snapshot of commit
`fb54c3e448c88caf083be01aed6fcf3f8711a571`, after the
[section audit](../section-proof-contracts/results.md). At that point the
[live registry](../../literate/proof-contracts.csv) contained 174 contracts.
The [implementation results](results.md) reconcile this snapshot with the
later registrations and chapter proofs. The planning tables below remain frozen.
Chapter 1 is expository. The numerical scope is the 135 theorem-bearing
fourth-edition sections in Chapters 2–35, excluding the ten supplementary
edition mappings. Supplemental declarations below are additional names in
chapter trust files, a different population from those ten mappings.

## Start here

- Use [chapters.csv](chapters.csv) to allocate review time and
  [sections.csv](sections.csv) to find the live contract IDs and proposed work
  in one section. Read section numbers as text, including trailing zeros.
- Filter [triage.csv](triage.csv) by full Lean name for the evidence behind
  each of the 1,855 decisions. These are preliminary routing decisions.
- Use [candidates.csv](candidates.csv) for the precise 140 declarations,
  motivation, edge cases, locations and trust changes. The D numbers identify
  work items in this snapshot. Assign stable descriptive registry IDs at
  implementation time.
- Use [proof-tracks.csv](proof-tracks.csv) to see what is already known, the
  next proof and a proposed acceptance test for each theorem-bearing chapter.
  The suggested targets require feasibility checks and proofs.

## Reconcile the counts first

| Population | Names | Registered | Proposed additions | Registered if accepted | Remaining |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Selected theorems](../../clrs-theorems.csv) | 1,689 | 127 | 121 | 248 | 1,441 |
| Supplemental declarations | 166 | 47 | 19 | 66 | 100 |
| Distinct names | 1,855 | 174 | 140 | 314 | 1,541 |

All 1,689 selected theorems passed the named inventory check. The other 166
names consist of 165 theorems and one definition. The chapter files contain
546 explicit axiom checks covering 380 selected and 166 supplemental names.
The live registry spans all 135 sections with 92 regression files. Only
106 sections currently have a registered **selected** result. In 29 sections
the contract points to a supplemental result. Only nine sections have every
selected name registered.

The question concerns **1,689 − 127 = 1,562** selected theorems. A contract
records a claim, premises, model, charged operations and a tested use. It is
possible to prove a theorem in Lean while leaving its intended public use,
failure conditions or cost interpretation untested. Registering helper lemmas
one by one also creates maintenance work whenever a proof is reorganized.

### What existing evidence can tell us

The following observations on the 1,562 overlap. They count names once per
column, regardless of the number of tests or callers.

| Evidence | Names | What the measurement establishes |
| --- | ---: | --- |
| Standalone example | 157 | A compiled example refers to the declaration directly or through file-local helpers. |
| Dependency of a live result | 603 | The declaration occurs along a path through library bodies from one of the 174 roots. 126 have a one-edge path. |
| Explicit chapter axiom check | 253 | A chapter trust file names it in an axiom check. This checks the proof's trust boundary. |
| None of these three | 718 | Prioritize inspection. Other evidence such as named test theorems, computation and library clients can exist. |

There are 62 names in both of the first two groups, so the union is 698.
Seventeen sections have no selected name reached by this example scan.
A helper reachable from an MST proof may have a much wider input domain than
the one used there. A graph edge alone gives no assurance about that domain.
Likewise, an example that computes the right answer can succeed without
referencing the theorem.

## Decide what to register

Read the conclusion and its quantifiers alongside the calling code and the
existing contract. Promote a result when there is a distinct, user-visible
obligation and a plausible mistake a test could catch. Use this order.

1. **Public behavior.** Check success and failure, existence and witness
   validity, preservation of input or state, and the complete answer. If
   conditional soundness would allow an implementation that always fails,
   prioritize success on the stated domain.
2. **Quantitative guarantees.** Check the actual input distribution, comparator,
   units, preprocessing and excluded work. Connect an output and its resource
   bound to the same execution when claiming both. Keep expected, worst-case,
   amortized and finite-horizon statements separate.
3. **Reusable interfaces.** Promote a representation change, a reduction in
   both directions, a data structure invariant or an exchange theorem if it is
   used independently. Prefer a result that subsumes both directions under the
   same assumptions. Preserve separate results if one direction needs fewer
   assumptions and callers rely on that.
4. **Internal support.** Group proof steps by the precise claim they support.
   For a type alias, expansion, reindexing lemma or arithmetic step, retain a
   named parent and explanation or an explicit internal classification. Leave
   a separate exercise in its own group if it has no parent. Promote any
   independently useful result uncovered in that pass.
5. **Missing implication.** Narrow an overstatement immediately. If a stronger
   guarantee needs a trace, data representation, witness or new argument,
   record the missing theorem and route it to the proof workstream.

For example, §18.1 should first test `searchExec_true_iff` under sortedness
and child bounds. Exercise both directions, both outer children and a miss.
The one-way soundness result has weaker premises. Preserve that distinction
in the section review even when the equivalence is the primary contract.

### Exclusive queue for all remaining selected theorems

The first matching row wins. The separate evidence columns retain overlapping
observations. This order explains why the example queue has 141 rows while
157 names have example evidence.

| Disposition | Count | Required action before closing |
| --- | ---: | --- |
| `candidate` | 121 | Implement or give a specific reason for merging, replacing or deferring each candidate. |
| `review-note` | 48 | Revisit the existing [semantic review](../../audits/semantic-signals.csv) and compare the public claim to the actual operands. Escalate overstatements. |
| `example` | 141 | Inspect the example and its premises. Capture a reusable client or add a missing boundary. |
| `dependency` | 494 | Identify the parent claim and check whether its use exercises the relevant cases. Separate stronger independent conclusions. |
| `trust` | 121 | Read the statement and check whether a chapter axiom check alone is appropriate for its role. |
| `proposed-dependency` | 70 | Revisit the link after the candidate is implemented. Requeue it if the parent changes or is dropped. |
| `section-review` | 567 | Inspect in 96 section groups. Find an independent result, a defensible family, a missing proof or a specific internal role for each name. |
| **Total** | **1,562** | Require a decision on each row, including any newly elevated result. |

The 48 reviewed signals comprise 16 model, 10 alias, 10 interface, 7 definition
and 5 erasure notes. The scan across all names found 39 definitionally equal
comparisons and 11 repeated types. All 50 had reviews, including two live
contracts. These flags warrant interpretation. They do not establish defects.
The 100 supplemental names outside the live and proposed sets divide into
23 example, 48 dependency and 29 trust rows. Review these with their chapter.

For workload planning, §3.3 has 45 `section-review` rows, §16.4 has 25,
§9.3 has 24, §17.1 has 22 and §18.3 has 21. A high count can reflect the size
of a proof. In Chapter 18, 147 selected results have zero direct contracts,
yet 90 occur below the live roots. The three existing page contracts cover
deletion, insertion and fused deletion. Start with five additional results on
search, the height bound, insertion and deletion height changes, and lookup
after insertion. Review the remaining 46 unclassified results in their three
sections, including the claims about page visits.

### Read the tables without double counting

In the two summaries, `selected_missing` is the baseline gap. The columns
`example_hits`, `contract_dependencies`, `chapter_axioms` and `none_of_three`
refer to that gap. The seven disjoint counts are `selected_proposed` and the
six columns from `review_note` through `section_review`. Supplemental additions
are separate. The five phase columns include both populations.

In the full table, `existing` marks live contracts. The example location is a
witness, preferring the registered file and then a chapter-local use.
`contract_ancestor` and `candidate_ancestor` each give one shortest upstream
root, excluding self. A proposed root is an existing Lean declaration whose
registration is pending. Treat a blank as no matching observation for that
column. The 100 supplemental rows without a contract or proposal have only a
chapter assignment here. Chapter and section ownership follow the edition
mapping and trust files. Historical Lean namespaces can disagree with the
fourth-edition chapter numbers.

## Six implementation phases

Use a small group of related claims per change, typically four to six, and
review one family at a time. Keep the contract and proof workstreams
independently testable. Freeze this baseline before changing either. The
totals are forecasts conditional on all candidates being accepted unchanged.
Replacements, discoveries and newly proved results should change the totals.

| Phase | Scope | Selected + supplemental | New chapter checks | Unclassified rows to read | Projected live total |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | Consequential gaps across 13 sections | 5 + 15 | 4 | Establish review format | 194 |
| 2 | Chapters 2–11 | 31 + 2 | 15 | 208 in 32 sections | 227 |
| 3 | Chapters 12–19 | 36 + 1 | 26 | 208 in 26 sections | 264 |
| 4 | Chapters 20–29 | 33 + 1 | 25 | 80 in 24 sections | 298 |
| 5 | Chapters 30–35 | 16 + 0 | 14 | 71 in 14 sections | 314 |
| 6 | Reconcile every row and automate checks | Recount | Verify | Zero unassigned names | Recount |

### 1. Test whether the library delivers the advertised result

Start with §27.3 and §9.3. They illustrate the two failure modes of a count
based on one contract per section. The first has a registered feasibility
claim. The second has both a budget and a rank guarantee, yet a small example
never takes the recursive pivot branch.

| Sections | Items | Acceptance condition |
| --- | ---: | --- |
| 27.3 | 3 | Keep `cache-inhabited`. Add the exact LRU upper bound including the additive capacity, the finite adversarial trace bound and the stateful-policy impossibility result. Distinguish the three comparator models. |
| 9.2–9.3 | 3 | For a valid rank, obtain an answer and its rank certificate. Test both sides of the pivot bound and the recursive threshold. Include invalid ranks and ties. |
| 2.3, 7.3 | 3 | Test sortedness and permutation for counted merge sort. Test scheduled subarray quicksort including the exterior and equal-key triangular comparisons. |
| 11.5 | 2 | Separate the expected indexed build charge and lookup probe count. State the input law, encoder premise and excluded encoder work. |
| 21.2, 22.1, 22.3, 23.3 | 6 | Add conditional Prim optimality, successful Bellman–Ford paths and edge visits, sparse Dijkstra work, and both success and work for sparse Johnson. Exercise isolated vertices and a negative cycle outside the source component. |
| 24.2, 25.3, 28.2 | 3 | Check the early-stopping flow budget on positive support, the five Hungarian counters, and the determinant-zero failure equivalence for inversion. |

The [existing selection example](../../../tests/Chapter_09_Closure.lean)
uses seven keys. The
[pivot implementation](../../../src/CLRSLean/FourthEdition/Chapter_09/Section_09_3_Selection_In_Worst_Case_Linear_Time.lean)
falls back below 50. Temporary Lean clients verified the last valid rank at
sizes 49 and 50, pivot 27 and strict counts 27 and 24 on `List.range 52`,
a rank certificate at 51 and failure at 52. For capacity two and requests
`[0,1,0,2,2]`, LRU missed three times and the flush algorithm four. A
separate application of the lower bound produced the existential statement
with ten misses and at most eight offline phase misses. These are pilot
checks. The public fixtures and contract rows are still to be written.

### 2. Foundations, sorting and selection

Review the 511 selected gaps in these chapters, including three phase-one
selected proposals. Prioritize §3.3 and the all-input transfer in §4.6.
Record positivity, monotonicity and threshold premises. Separate comparisons
from work and position-based sampling from distinct-key distributions. In
§6.5 verify the inactive suffix and the failure case. In §11.4 test the exact
probe order, table occupancy and an unsuccessful lookup. Open proof tracks
9 and 11 as soon as their interfaces are stable.

### 3. Data structures, dynamic programming and greedy algorithms

Review 564 selected gaps. Check pointer reconnection after a right rotation,
cache consistency after memoization, reconstruction of witnesses, and the
difference between a logical state and an array with unused cells. Pair
rank and interval lookup with the shape hypotheses of their cost bounds.
Check B-tree root splits, root contraction and duplicate keys. Link disjoint
set outputs to the state used by graph algorithms. Open proof tracks 15 and 18.

### 4. Graphs, parallel algorithms, online algorithms and optimization

Review 315 selected gaps including two selected proposals from phase one.
Use exact edge enumerations, distinguish a reachable negative cycle from
one anywhere in the graph, and check path reconstruction even at zero weight.
Separate positive capacity support from all possible arcs and work from
span. Give the §26.2 and §26.3 clients fourth-edition file ownership. In
§29.3 test weak duality, strong duality and the returned certificate against
the same primal formulation. Open proof tracks 22 and 23.

### 5. Transforms, arithmetic, strings, learning and reductions

Review 172 selected gaps. Match FFT roots to the padded length and distinguish
gate depth from work. Keep the arithmetic client tied to its public argument
order. Separate suffix index construction, binary search and reporting. In
§33.3 contrast the finite bound for an arbitrary comparator with the family
of runs using a horizon-dependent step and a minimizer. Pair membership
equivalence with polynomial-time construction for the *same* Cook–Levin map.
Test the hypothesis on clause width, the largest set size in the harmonic
bound and the full retained list for approximate subset sum. Open proof
track 32.

### 6. Reconcile, automate and publish a local audit report

1. Record a decision for every name with its type hash or qualified signature,
   section or owning chapter, rationale and evidence. Permit a contract, a
   named family with a stated scope, an explicitly internal or compatibility
   role, or an open proof task with a precise missing implication. Keep open
   tasks visible and count them separately from verified behavior.
2. Recompute the selected, supplemental and registry joins. Reject missing,
   duplicate, moved or stale names and anonymous deferrals. Reopen a family
   when its anchor, scope, premises or test changes. Preserve each of the
   original 174 contracts or record the reviewed replacement. Keep 135
   section representatives. Review all 50 semantic signals and any new flags.
3. Exercise negative fixtures for a same-suffix namespace swap, a test that
   only mentions a declaration in its type, an orphaned parent, a changed
   proposition, a weakened cost unit and an incorrect chapter. The latter
   semantic changes need human review even if the tests elaborate.
4. Add a separate proof-body check for changed contract files and a complete
   release run in CI. Keep the scan of all library bodies diagnostic. Compiler
   generated proof names and precise shortest paths are unstable.
5. Recount accepted items, superseded items, residual gaps, unverified
   assumptions and proof-track status by chapter. Include the exact commit,
   diff, commands, failures and warnings in the local handoff. Leave website
   rendering, publication and paper drafting outside this work.

### Seven sections where a supplemental contract can remain primary

The proposal introduces the first selected contract in 22 of the 29 sections
that lack one, taking that measure to 128 of 135. Revisit the other seven in
their chapter pass. The rationale for keeping their current owners is specific.

| Section | Interface to protect |
| --- | --- |
| 9.2 | Scheduled selection returns a rank witness. Audit the separate rank wrappers for independent callers. |
| 13.3 | Counted insertion already combines membership, validity and work under explicit shape and ordering assumptions. |
| 22.1 | Source-relative failure and successful paths allow cycles outside the reachable component. |
| 22.2 | Counted DAG execution includes producing the order, relaxing edges and recording the work. |
| 22.3 | Stored sparse rows allow isolated vertices. The selected edge-only simplification assumes the vertex count is at most twice the edge count. |
| 28.2 | The counted inverse interface covers both shared decomposition and singular failure once the proposed companion is in place. |
| 29.1 | The registered slack-extension result states uniqueness as well as existence. The proposed general LP classification is a separate claim. |

## Proof work beyond contract coverage

The [34 proof tracks](proof-tracks.csv) have their own exit criteria. Give
each a source review, a statement of the missing implication, a prototype,
a refinement proof, boundary tests and a contract for each new public
obligation. If an existing result already implies the target, supply the
composition and avoid a duplicate implementation. A failed conjecture should
yield a counterexample and revised scope. None of these potential new
declarations is included in the estimate of 314.

| First wave | New evidence worth obtaining |
| --- | --- |
| 9 | Count the comparisons actually made by deterministic selection, including nested pivot selection. Prove erasure and justify the linear constant independently of the current symbolic budget. |
| 11 | Account for external keys without an assumed inverse encoder. State the sampling, retry and collision assumptions of the actual table builder. |
| 15 | Refine the optimal offline caching schedule with precomputed next occurrences and resident priorities. Preserve the deterministic tie rule and count preprocessing. |
| 18 | Return the answer, page visits and separator comparisons in one search. Prove agreement with the current search and bound in-page comparisons. |
| 22 | Supply a reachable negative-cycle witness on failure and prove that dropping it recovers the existing result. |
| 23 | Prove that Floyd reconstruction succeeds whenever reachable under the stated cycle assumptions. The current weight result assumes nonempty output. |
| 32 | Reuse a prebuilt suffix array for many queries. Account for accesses, character comparisons and reporting on the same data structure. |

Wave two covers 19 additional chapters. Wave three covers eight larger
extensions and compositions. The related chapters column flags opportunities
for reuse. For Kruskal, compose counted sorting and the forest trace from
Chapters 2 and 19. Use Chapter 4's padding convention before combining parallel
Strassen products in Chapter 26. Agree on the representation of antiparallel
arcs in Chapter 24 before transferring optimality to the LP in Chapter 29.
The first wave can proceed in parallel with the chapter reviews.

## Validation protocol

Of the 140 proposed names, 56 already have a chapter axiom check and 84 need
one. The example scan found 21 chapter-local clients to inspect, four to port
and 115 without a matching example. The four ports are the LRU comparison
for §15.4 and three parallel results for §§26.2–26.3, all found in Chapter 27
test files. Keep useful existing clients. Add a focused chapter-local example
for every new obligation, including a failure or limiting case where applicable.

For each accepted declaration write the claim, premises, representation and
units in English. Keep the qualified name, a typed example with its expected
proposition, the chapter axiom check and a linked independent regression.
Check the proof actually uses the intended declaration. An unqualified
`lru_k_competitive` can refer to a different comparator. Prefer fully qualified
applications for ambiguous names.

Run touched files and chapter gates after each change. At integration, follow
the [verification workflow](../../workflows/lean-fast-verification.md) and
run the complete gates on the same revision.

```sh
.venv/bin/python scripts/check_repository.py
python3 scripts/check_section_reviews.py
lake build CLRSLean CLRSLean.FourthEdition.Chapter_23.Section_23_3_Johnsons_Algorithm.DijkstraCore
lake env lean tests/Trust/TheoremInventory.lean
python3 scripts/check_v1_trust_gate.py
lake env python3 scripts/check_lean_tests.py --review --prebuilt
lake env python3 scripts/check_contract_uses.py --jobs 4 --report /tmp/clrs-depth-uses.csv
lake env python3 scripts/check_lean_tests.py --all --prebuilt
python3 scripts/check_semantics.py --report /tmp/clrs-depth-semantics.csv
git diff --check fb54c3e448c88caf083be01aed6fcf3f8711a571 HEAD
```

## How the planning snapshot was measured

The inventory check verified names and types against compiled imports. The
semantic scan covered the union of the inventory and chapter trust targets.
All 140 candidates also elaborated under `#check` and `#assert_axioms`. These
checks establish that the named results exist with allowed dependencies.
Their proposed regression cases still need to be implemented and reviewed.

The standalone list had 777 files outside the trust directory. A temporary
extension of the [body checker](../../../scripts/check_contract_uses.py)
located 1,896 anonymous examples in 273 files and re-elaborated temporary
copies. In 17 Chapter 34 files containing data-valued witnesses the copies
used private noncomputable definitions to preserve example terms. Other
files used private theorems. Follow only file-local bodies before matching
the exact qualified target. This found 364 distinct targets, including 284
selected names, 80 supplemental names and all 174 registrations in their
assigned files. The 504 files without detected examples were enumerated only.

A separate traversal read the bodies of 97,407 compiled declarations owned
by CLRSLean modules, including definitions and generated helpers. Starting at
the live and proposed roots separately, breadth-first search followed constants
in declaration values, excluding references found solely in declaration types.
The resulting paths describe use in this build. They cannot establish logical
necessity, premise coverage, performance of generated machine code or fidelity
to every exercise in the textbook. The blanket library build and full test run
above are gates for future implementation.
