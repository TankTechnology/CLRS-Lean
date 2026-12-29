import CLRSLean.FourthEdition.Chapter_09.Section_09_1_Minimum_And_Maximum
import CLRSLean.FourthEdition.Chapter_09.Section_09_2_Selection_In_Expected_Linear_Time
import CLRSLean.FourthEdition.Chapter_09.Section_09_2_Selection_In_Expected_Linear_Time.PositionExpectation
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time.MeasuredSelect
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time.Randomized_Select

/-!
# Chapter 9 — Medians and Order Statistics

Native fourth-edition chapter guide.

## Current source

This guide sources fourth-edition §9.1–§9.3 from the native section modules
under {lit}`CLRSLean.FourthEdition.Chapter_09`.  Declarations retain the
{lit}`CLRS.Chapter09` namespace; the legacy import {lit}`CLRSLean.Chapter_09`
and its {lit}`Section_09_*` modules forward to these sources during the
compatibility period.

Chapter 9 is structurally represented by Sections 9.1--9.3.  Section 9.1 is
complete for the simultaneous pairwise minimum/maximum algorithm and the CLRS
{lit}`3 * floor(n / 2)` comparison bound.  Sections 9.2 and 9.3 are complete
for the advertised functional and comparison-cost models: RANDOMIZED-SELECT
has a schedule-driven path cost, fresh per-call uniform choices, a bridge to
the CLRS larger-side majorizer, and expected partition-work cost at most
{lit}`4 * c * n`; recursive median-of-medians SELECT has a budget of
at most {lit}`100n` when charging one unit per key at partition time. Its
counted refinement returns the same result and makes at most {lit}`60n`
binary key comparisons, including all nested pivot construction. This
bound follows by induction on the measured run. The position-based selector
also samples directly from
the current unsorted list. It inspects at most {lit}`4n` keys and performs
at most {lit}`8n` binary key comparisons in expectation, including on
inputs with duplicates.

## Sections

* 9.1 proves simultaneous minimum/maximum correctness and the pairwise
  comparison bound.
* 9.2 proves duplicate-aware rank selection, pivot-style SELECT correctness,
  schedule-cost erasure, and the fresh-choice randomized expected-cost bridge.
  The [position-based selector](CLRSLean/FourthEdition/Chapter_09/Section_09_2_Selection_In_Expected_Linear_Time/PositionSelect/)
  partitions the input in one traversal and records the comparisons made
  on each branch. Its [expectation proof](CLRSLean/FourthEdition/Chapter_09/Section_09_2_Selection_In_Expected_Linear_Time/PositionExpectation/)
  transfers the rank recurrence by summing over the same pivot occurrences.
* 9.3 proves recursive median-of-medians SELECT correctness and its complete
  worst-case comparison bound. The {lit}`MeasuredSelect` implementation uses
  insertion sort within complete groups and below the cutoff. It counts
  one or two binary comparisons per visited key during partitioning.

## Closure interface

The chapter's main public results are
{lit}`CLRS.Chapter09.minMax?_correct`,
{lit}`CLRS.Chapter09.minMax?_comparisons_le`,
{lit}`CLRS.Chapter09.randomizedSelectCostWithSchedule_rankCorrect`,
{lit}`CLRS.Chapter09.randomizedSelectExpectedCostFuel_succ`,
{lit}`CLRS.Chapter09.randomizedSelectExpectedCost_le_randSelectExpectedCost`,
{lit}`CLRS.Chapter09.randomizedSelectExpectedCost_linear_bound`,
{lit}`CLRS.Chapter09.PositionSelect.select_success`,
{lit}`CLRS.Chapter09.PositionSelect.select_erase`,
{lit}`CLRS.Chapter09.PositionSelect.mean_scanned`,
{lit}`CLRS.Chapter09.PositionSelect.expectedComparisons_linear`,
{lit}`CLRS.Chapter09.recursiveMedianOfMediansSelect?_correct`,
{lit}`CLRS.Chapter09.recursiveMedianOfMediansComparisonCost_linear_bound`,
{lit}`CLRS.Chapter09.MeasuredSelect.select_erase`,
{lit}`CLRS.Chapter09.MeasuredSelect.select_comparisons_le`, and
{lit}`CLRS.Chapter09.MeasuredSelect.select_correct`.
The proof map records the supporting theorem inventory.

## Completion boundary

The rank-based recurrence charges {lit}`c * currentLength` per visited list.
The position-based selector uses the sampled index directly and counts
partition inspections and binary key comparisons. Both models use fresh
conditional uniform choices. Neither accounts for random-number generation,
list indexing, memory allocation or hardware costs. The selection routines
use lists and do not implement mutable in-place partitioning.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
