import CLRSLean.FourthEdition.Chapter_16.Section_16_1_Amortized_Framework.Section_16_2_Stack_And_Counter.StackExecution
import CLRSLean.Chapter_17
import CLRSLean.FourthEdition.Chapter_16.Section_16_1_Amortized_Framework
import CLRSLean.FourthEdition.Chapter_16.Section_16_2_The_Accounting_Method
import CLRSLean.FourthEdition.Chapter_16.Section_16_3_The_Potential_Method
import CLRSLean.FourthEdition.Chapter_16.Section_16_4_Dynamic_Tables
import CLRSLean.FourthEdition.Chapter_16.Section_16_4_Dynamic_Tables.Section_16_4_Mutable_Array_Tables
import CLRSLean.FourthEdition.Chapter_16.Section_16_4_Dynamic_Tables.ArrayTrace

/-!
# Chapter 16 — Amortized Analysis

This is the canonical CLRS fourth-edition chapter guide during the migration
period.

## Current source

Sections 16.1--16.4 are native fourth-edition sections. Each method now has a
canonical reader page: aggregate analysis, the accounting method, the
potential method, and dynamic tables. The stack and counter proofs are
presented with the accounting method.
Declarations retain the legacy `CLRS.Chapter17` namespace during the
compatibility period; the third-edition-numbered imports
{lit}`CLRSLean.Chapter_17` and {lit}`CLRSLean.Chapter_17.Section_17_*` forward
to these sources.

## Implementation details

The supporting implementation pages remain available outside the main sidebar:

* [Stack and Counter Examples](CLRSLean/FourthEdition/Chapter_16/Section_16_1_Amortized_Framework/Section_16_2_Stack_And_Counter/)
* [Stack Execution and Linear Work](CLRSLean/FourthEdition/Chapter_16/Section_16_1_Amortized_Framework/Section_16_2_Stack_And_Counter/StackExecution/)
* [Array Tables and Sharper Potential](CLRSLean/FourthEdition/Chapter_16/Section_16_4_Dynamic_Tables/Section_16_4_Mutable_Array_Tables/)

## Coverage boundary

{lit}`ArrayTable.execute_correct` relates mixed array updates to a list of live
values and replies. The projected trace accounts separately for writes and copies.

The native sections supply the fourth-edition amortized-analysis facade
(§16.1 aggregate analysis, §16.2 the accounting method, §16.3 the potential
method, §16.4 dynamic tables). The mixed stack executor returns the final
stack, removed values per command, and actual successful PUSH/POP counts.
Its exact conservation law proves that from empty, total popped cells cannot
exceed pushed cells, even with arbitrary interleaved MULTIPOP requests. Counting
one event per command and per pushed/popped cell gives at most {lit}`3n` charged
work. This excludes allocation and element-representation internals.

§16.4 includes the sharper load-factor
potential with constant {lit}`≤ 3` insert/delete amortized bounds and the
interleaved insert/delete trace amortized analysis (`≤ 3n` total cost from the
empty table). The trace charges logical copies. Array insertion appends to
the live prefix and records a separate capacity. The namespace migration `CLRS.Chapter17` → `CLRS.Chapter16` is
tracked chapter by chapter.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
