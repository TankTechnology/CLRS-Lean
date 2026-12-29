import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO.Insertion
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO.DeletionBounds
import CLRSLean.FourthEdition.Chapter_18.Section_18_3_B_Tree_Deletion.WellFormed

/-!
# B-tree page reads and writes

Each operation returns its updated tree and the counters for that execution.
A node occupies one page. Every recursive entry reads it, even when the
caller just examined it. Each inspected child or sibling costs another read.
The predecessor and successor walks count every page visited, once per walk.
No cache reuse is assumed between walks.

A leaf or ordinary rebuilt parent costs one write. A split or borrow writes
the parent and two children. A merge writes the parent and combined child.
Root normalization reads the root and writes the root pointer if it contracts.
Page allocation, reclamation, separator comparisons and the representation
costs of Lean lists are outside this abstract I/O model.

The deletion theorem separates the general multiset case from unique keys.
With unique keys, a predecessor or successor is extreme in the selected
subtree. It remains extreme after repairs and cannot be an internal separator
there. Thus there is at most one replacement walk. With duplicate keys this
argument need not apply, so we also give a bound allowing repeated walks.

## Modules

* {lit}`Model` defines the counters and their composition.
* {lit}`Insertion` measures splits and relates insertion to its descent bound.
* {lit}`Deletion` executes deletion and root contraction with page counters.
* {lit}`DeletionBounds` proves the bounds for unique and repeated keys.

The two theorems below combine the measured costs with the verified
updates' key and structural invariants.
-/

namespace CLRS.Chapter18.BTree.PageIO

/-- The counters and the key permutation refer to the same updated tree. -/
theorem insertRootIO_correct (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormed t tr) :
    let r := insertRootIO t x tr
    (keysOf r.tree).Perm (keysOf tr ++ [x]) ∧ WellFormed t r.tree ∧
    r.counts.total ≤ 5 * diskAccessBound t (totalKeys tr) + 1 := by
  obtain ⟨he,hb⟩ := insertRootIO_spec t x tr
  obtain ⟨hp,hw,_⟩ := insertRoot_correct t x ht hwf
  dsimp only
  rw [he]
  refine ⟨hp,hw,?_⟩
  have := insertRootCost_le_diskAccessBound t ht hwf x
  omega

/-- Key-bag semantics and a logarithmic page bound for unique keys. -/
theorem deleteRootIO_correct (t x : Nat) (ht : 2 ≤ t) {tr : BTree}
    (hwf : WellFormedUnique t tr) :
    let r := deleteRootIO t x tr
    keyBag r.tree = (keyBag tr).erase x ∧ WellFormedUnique t r.tree ∧
    r.counts.total ≤ 8 * diskAccessBound t (totalKeys tr) := by
  dsimp only
  rw [deleteRootIO_eq t x ht hwf.1]
  refine ⟨composedDeleteRoot_keyBag t x ht hwf.1, composedDeleteRoot_wellFormedUnique t x ht hwf, ?_⟩
  have h := deleteRootIO_le_height t x ht hwf
  have := wellFormed_height_log_bound t ht hwf.1
  unfold diskAccessBound
  omega

end CLRS.Chapter18.BTree.PageIO
