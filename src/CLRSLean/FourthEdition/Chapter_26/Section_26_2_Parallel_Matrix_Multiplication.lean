import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.S1_CostModel
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.S2_Recurrences
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.S3_AllInputBounds
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Definitions
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Correctness
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Costs
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMatrix.Padding

/-!
# 26.2. Parallel Matrix Multiplication

This is the canonical fourth-edition reader page for P-MATRIX-MULTIPLY.  It
directly exposes the executable matrix definitions, value-correctness proofs,
and execution-attached work and span analysis imported above.

## Formalized content

The P-ADD and P-MATMUL kernels recurse on square matrices of dimension
{lit}`2^k`. For any dimension {lit}`n`, {name}`CLRS.Chapter27.pAddPadded` and
{name}`CLRS.Chapter27.pMatMulPadded` extend the inputs by zero to the next
power of two, run those kernels, and crop the output. Their returned values
equal ordinary matrix addition and multiplication over any ring.

For positive {lit}`n`, the padded addition uses {lit}`Θ(n²)` work and
{lit}`Θ(log n)` span. The padded product uses {lit}`Θ(n³)` work and
{lit}`Θ(log² n)` span, including each sequential P-ADD phase. For example,
two {lit}`3 × 3` inputs use a {lit}`4 × 4` multiplication with work 214 and
span 15. The proofs read the work and span from each execution record.

Status: `proved` in the scalar and fork/join model. Functional zero extension,
reindexing, and cropping carry no charge. The model excludes physical copying,
allocation, and runtime scheduling.
-/

/-!
## Related proofs and executions

* [Seven parallel products](CLRSLean/FourthEdition/Chapter_26/Section_26_2_Parallel_Matrix_Multiplication/SevenProducts/)
-/
