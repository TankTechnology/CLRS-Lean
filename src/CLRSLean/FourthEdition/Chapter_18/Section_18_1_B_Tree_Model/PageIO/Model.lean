import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model

/-!
# Page counters for B-tree updates

A {lit}`Result` pairs the updated tree with its read and write counts. The
{lit}`helperReads` field separates predecessor and successor walks so that the
effect of duplicate keys can be bounded independently. {lit}`frame` adds the
local charge as each recursive call rebuilds its parent.
-/

namespace CLRS.Chapter18.BTree.PageIO

structure Counts where
  reads : Nat
  writes : Nat
  helperReads : Nat := 0
  deriving DecidableEq, Repr

def Counts.total (c : Counts) : Nat := c.reads + c.writes + c.helperReads

structure Result where
  tree : BTree
  counts : Counts
  deriving Repr

def frame (localCost : Counts) (rebuild : BTree → BTree) (r : Result) : Result :=
  ⟨rebuild r.tree, ⟨localCost.reads + r.counts.reads,
    localCost.writes + r.counts.writes, localCost.helperReads + r.counts.helperReads⟩⟩

def splitCost : Counts := ⟨2, 3, 0⟩
def descendCost : Counts := ⟨2, 1, 0⟩
def borrowCost (siblings : Nat) : Counts := ⟨2 + siblings, 3, 0⟩
def mergeCost (siblings : Nat) : Counts := ⟨2 + siblings, 2, 0⟩

end CLRS.Chapter18.BTree.PageIO
