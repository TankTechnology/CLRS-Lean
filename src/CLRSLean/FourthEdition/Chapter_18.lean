import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.Search
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.HeightBound
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.RunningTime
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.BinarySearch
import CLRSLean.FourthEdition.Chapter_18.Section_18_2_B_Tree_Insertion
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Invariant
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Rotation
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Repair
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Preservation
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Reassembly
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.MergeReassembly
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.RotationBounds
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.RotationReassembly
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.ComposedPreservation
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.KeyMultiset
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.ExactReassembly
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Exact
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Subset
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.SameDepthHeight
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Sorted
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.ChildBounded
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.Occupancy
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.WellFormed
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.FusedBounds

/-!
# Chapter 18 — B-Trees

This is the canonical CLRS fourth-edition chapter guide during the migration
period.

## Current source

Sections 18.1--18.3 are native fourth-edition sections (definition of B-trees,
basic operations on B-trees, and deleting a key from a B-tree), imported
directly from
[Section 18.1](CLRSLean/FourthEdition/Chapter_18/Section_18_1_B_Tree_Model/),
[Section 18.2](CLRSLean/FourthEdition/Chapter_18/Section_18_2_B_Tree_Insertion/),
and
[Section 18.3](CLRSLean/FourthEdition/Chapter_18/Section_18_3_B_Tree_Deletion/).
Section 18.1 includes the nested search, height-bound, and running-time
developments; section 18.3 includes the nested deletion-invariant and
reassembly developments.  Declarations retain the `CLRS.Chapter18` namespace
during the compatibility period; the third-edition-numbered imports
{lit}`CLRSLean.Chapter_18` and {lit}`CLRSLean.Chapter_18.Section_18_*`
forward to these sources.

## Coverage boundary

{lit}`BinarySearch.execute_correct` connects the separator-guided lookup to
a binary search in each visited page. The run returns the same membership bit
and records the exact descent count. It charges at most
{lit}`Nat.log 2 (2*t - 1) + 2` key comparisons per page at minimum degree
{lit}`t`, excluding list indexing and physical I/O. For insertion and deletion the
[page-I/O companion](CLRSLean/FourthEdition/Chapter_18/Section_18_1_B_Tree_Model/PageIO/)
returns trees and per-execution counts. {lit}`PageIO.insertRootIO_correct` and
{lit}`PageIO.deleteRootIO_correct` connect these results to the verified
operations and their logarithmic bounds. Counts include splits, inspected
siblings, rotations, merges, root contraction and predecessor/successor walks.

For minimum degree at least two and height {lit}`h`, insertion costs at most
`5(h + 3) + 1` page operations. Deletion on a well-formed tree with unique keys
costs at most `8h + 9`. With duplicates an extreme key can also be an internal
separator, causing repeated replacement walks. {lit}`PageIO.deleteRootIO_counts`
bounds ordinary reads and writes by `7(h + 1) + 2` and helper reads by
`(h + 1)²` in this more general model.

The single-descent variant {lit}`PageIO.deleteFused` removes the replacement
as it finds it. {lit}`PageIO.deleteFused_correct` proves that any well-formed
input, including repeated keys, yields a well-formed tree with one occurrence
erased and costs at most `6h + 4` page operations. Each node occupies one page.
These bounds exclude allocation, reclamation, in-page scans and Lean list copying.

See {lit}`docs/clrs-fourth-edition-map.csv` for the section-level mapping and
{lit}`docs/migrations/clrs4.md` for compatibility and deprecation policy.
-/
