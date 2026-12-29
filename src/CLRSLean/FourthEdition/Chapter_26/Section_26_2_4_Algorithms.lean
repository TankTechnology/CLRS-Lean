import CLRSLean.FourthEdition.Chapter_26.Section_26_1_Multithreading_Model
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.S1_CostModel
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.S2_Recurrences
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.S3_AllInputBounds
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Definitions
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Correctness
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Costs
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Padding
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMerge
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMergeSort
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelStrassen

-- Keep the original heading for existing fragment URLs. Site assembly uses
-- the reader title from literate.toml for the heading and table of contents.
/-!
# Chapter 26 Internal Parallel-Algorithm Index

For the algorithms and their proofs, read
[26.2. Parallel Matrix Multiplication](CLRSLean/FourthEdition/Chapter_26/Section_26_2_Parallel_Matrix_Multiplication/)
and [26.3. Parallel Merge Sort](CLRSLean/FourthEdition/Chapter_26/Section_26_3_Parallel_Merge_Sort/).
This page collects the supporting results for both sections. Parallel Strassen
is a separate extension.

## Main results

The imported modules provide an executable value/work/span layer for attaching
costs directly to algorithm results, executable and proved-correct P-ADD and
P-MATMUL algorithms, exact equalities between their recorded costs and their
execution recurrences, monotonicity and adjacent-power sandwiches for all four
matrix costs, power-of-two solutions, and all-input {lit}`Theta` results for
the numerical P-ADD and P-MATMUL cost extensions. The padded execution
theorems cover arbitrary square dimensions, including the work and span of
the full padded kernel. The earlier idealized P-MATMUL recurrence
retains its all-input upper bounds.  The imports also provide monotonicity,
adjacent-power sandwiches, and all-input {lit}`Theta` results for P-MERGE and
P-MERGE-SORT.  The compatibility extension retains the corresponding Strassen
recurrence results without presenting them as Chapter 26 main text.  The
executable binary lower bound used by P-MERGE additionally has a complete
duplicate-sensitive partition theorem and logarithmic work/span bounds.
{name}`CLRS.Chapter27.MergeSplit` and
{name}`CLRS.Chapter27.pMerge` implement the actual midpoint/binary-search
P-MERGE control structure, and {name}`CLRS.Chapter27.pMerge_correct` proves its
sortedness, permutation, and exact-length specification.  The pointwise
{name}`CLRS.Chapter27.pMerge_work_lower` and
{name}`CLRS.Chapter27.pMerge_work_upper` theorems prove its actual execution
has linear work.  The theorem {name}`CLRS.Chapter27.pMerge_span_upper` proves
the universal quadratic-logarithmic span upper bound, and sorted interleaved
power-of-two inputs attain the matching bound through
{name}`CLRS.Chapter27.pMerge_interleaved_span_lower`.
{name}`CLRS.Chapter27.pMergeSort` executes the textbook midpoint split,
parallel recursive sorting, and sequential P-MERGE phase;
{name}`CLRS.Chapter27.pMergeSort_correct` proves sortedness, permutation, and
exact output length for every input.  The exact step equations
{name}`CLRS.Chapter27.pMergeSort_work_step_eq` and
{name}`CLRS.Chapter27.pMergeSort_span_step_eq` connect its carried costs to the
recursion.  The pointwise pair {name}`CLRS.Chapter27.pMergeSort_work_lower` and
{name}`CLRS.Chapter27.pMergeSort_work_upper` proves executable Θ(n log n) work;
{name}`CLRS.Chapter27.pMergeSort_span_upper` gives the universal cubic-log span
bound, while {name}`CLRS.Chapter27.pMergeSort_worstFamily_span_lower` gives the
matching recursive witness family.

## Completion boundary

The executable P-MERGE-SORT cost gap is closed, and the parallel-Strassen
compatibility extension has been isolated from the main-text recurrence
modules.  No represented Chapter 26 main-text core proof obligation remains.

## Implementation details

* [Costed execution model](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/S1_CostModel/)
* [Parallel recurrences](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/S2_Recurrences/)
* [All-input bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/S3_AllInputBounds/)
* [Parallel matrix implementation](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/)
* [Parallel matrix definitions](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Definitions/)
* [Parallel matrix correctness](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Correctness/)
* [Exact execution costs](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/)
* [Exact cost recurrences](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/Definitions/)
* [Execution cost equalities](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/ExecutionEqualities/)
* [Matrix cost monotonicity](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/Monotonicity/)
* [Power-of-two matrix cost bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/PowerBounds/)
* [All-input matrix asymptotics](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/AllInputBounds/)
* [Parallel merge](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/)
* [Parallel merge definitions](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Definitions/)
* [P-MERGE split data](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/MergeSplit/)
* [P-MERGE](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/PMerge/)
* [Executable P-MERGE](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/PMerge/Definitions/)
* [P-MERGE correctness](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/PMerge/Correctness/)
* [P-MERGE order boundaries](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/PMerge/Correctness/Boundaries/)
* [P-MERGE permutation](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/PMerge/Correctness/Permutation/)
* [P-MERGE strong-induction proof](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/PMerge/Correctness/Main/)
* [Parallel merge correctness](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Correctness/)
* [P-MERGE costs](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/)
* [P-MERGE structural bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Structure/)
* [P-MERGE one-step costs](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Step/)
* [P-MERGE linear work](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Work/)
* [P-MERGE logarithmic work potential](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Work/LogPotential/)
* [P-MERGE pointwise work bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Work/Bounds/)
* [P-MERGE span](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Span/)
* [P-MERGE span envelope](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Span/Envelope/)
* [P-MERGE pointwise span bound](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Span/Bounds/)
* [P-MERGE witness lists](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Span/WitnessLists/)
* [P-MERGE interleaved lower bound](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/Costs/Span/LowerBound/)
* [P-MERGE-SORT](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/)
* [P-MERGE-SORT definitions](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Definitions/)
* [P-MERGE-SORT correctness](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Correctness/)
* [P-MERGE-SORT specification](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Correctness/Spec/)
* [P-MERGE-SORT strong-induction proof](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Correctness/Main/)
* [P-MERGE-SORT costs](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/)
* [P-MERGE-SORT one-step costs](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Step/)
* [P-MERGE-SORT recurrence links](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/RecurrenceLinks/)
* [P-MERGE-SORT work](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Work/)
* [P-MERGE-SORT work bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Work/Bounds/)
* [P-MERGE-SORT span](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Span/)
* [P-MERGE-SORT span upper bound](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Span/Bounds/)
* [P-MERGE-SORT span witness input](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Span/WitnessInput/)
* [P-MERGE-SORT map invariance](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Span/MapInvariance/)
* [P-MERGE-SORT span lower bound](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMergeSort/Costs/Span/LowerBound/)
* [Parallel-Strassen compatibility extension](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelStrassen/)
* [Parallel-Strassen recurrence extension](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelStrassen/Recurrences/)
* [Parallel-Strassen recurrence definitions](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelStrassen/Recurrences/Definitions/)
* [Parallel-Strassen recurrence monotonicity](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelStrassen/Recurrences/Monotonicity/)
* [Parallel-Strassen all-input bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelStrassen/Recurrences/AllInputBounds/)
* [Binary lower bound](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/LowerBound/)
* [Binary lower-bound definitions](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/LowerBound/Definitions/)
* [Binary lower-bound correctness](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/LowerBound/Correctness/)
* [Binary lower-bound costs](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMerge/LowerBound/Costs/)
-/
