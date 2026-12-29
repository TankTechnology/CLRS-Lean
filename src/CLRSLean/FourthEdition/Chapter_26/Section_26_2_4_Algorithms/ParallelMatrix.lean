import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Definitions
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Correctness
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Costs
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Padding

/-!
# CLRS Section 26.2 — Parallel Matrix Algorithms

This navigation module groups the executable {lit}`P-ADD` and {lit}`P-MATMUL`
definitions with their value-correctness theorems and exact execution-attached
work/span equalities for dimension {lit}`2^k`. The padding module extends the
executions, correctness proofs, and cost bounds to arbitrary square inputs.

## Implementation details

* [Definitions](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Definitions/)
* [Correctness](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Correctness/)
* [Exact costs](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/)
* [Cost recurrences](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/Definitions/)
* [Execution equalities](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/ExecutionEqualities/)
* [Cost monotonicity](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/Monotonicity/)
* [Power-of-two cost bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/PowerBounds/)
* [All-input cost bounds](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Costs/AllInputBounds/)
* [Padded executions](CLRSLean/FourthEdition/Chapter_26/Section_26_2_4_Algorithms/ParallelMatrix/Padding/)
-/
