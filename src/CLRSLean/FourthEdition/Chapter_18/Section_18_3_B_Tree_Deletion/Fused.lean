import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO.Deletion

/-!
# Single-descent B-tree deletion

A request either searches for a key or removes the first or last in-order
key. In the latter modes an equal separator never stops the descent. The
returned key repairs the waiting parent, avoiding a separate replacement
walk even with repeated separators.

At a miss we inspect the chosen child and one adjacent sibling. We can
borrow or merge with that sibling regardless of the other sibling's size.
The charges include three reads at an internal node, including the node
itself. Re-entry into a child incurs a new read. The height proofs are
erased, so no preparatory height computation is needed.
-/

namespace CLRS.Chapter18.BTree.PageIO.Fused

inductive Request where
  | key (x : Nat)
  | first
  | last

/-- The result carries the requested key, or the extreme found at the leaf. -/
structure Reply where
  key : Nat
  result : Result

/-- A recursive call can only address a strictly shorter tree. -/
abbrev Recur (tr : BTree) := (c : BTree) → heightOf c < heightOf tr → Request → Reply

variable {ks : List Nat} {cs : List BTree} {j sep : Nat} {l r : BTree}

def Reply.rebuild (z : Reply) (cost : Counts) (build : BTree → BTree) : Reply :=
  ⟨z.key, frame cost build z.result⟩

def splice (ks : List Nat) (cs : List BTree) (j : Nat) (c : BTree) : BTree :=
  node (ks.take j ++ ks.drop (j + 1)) (cs.take j ++ [c] ++ cs.drop (j + 2))

/-- The three ways to arrive at a separator and its adjacent children. -/
inductive Branch where
  | left (q : Request)
  | right (q : Request)
  | hit

/-- A hit removes the separator. On either miss, an underfull descent target
is repaired before recursion. All three cases may merge the same pair. -/
def pair (t : Nat) (go : Recur (node ks cs)) (branch : Branch)
    (j sep : Nat) (l r : BTree) (hl : cs[j]? = some l) (hr : cs[j+1]? = some r) : Reply :=
  let dl : heightOf l < heightOf (node ks cs) := heightOf_mem_lt (List.mem_of_getElem? hl)
  let dr : heightOf r < heightOf (node ks cs) := heightOf_mem_lt (List.mem_of_getElem? hr)
  let both := max_lt dl dr
  let merged := fun q =>
    (go (mergeNodes l sep r) (by rw [heightOf_mergeNodes_eq_max]; exact both) q).rebuild
      (mergeCost 1) (splice ks cs j)
  match branch with
  | .left q =>
    if t ≤ numKeys l then
      (go l dl q).rebuild ⟨3,1,0⟩ (fun c => node ks (cs.set j c))
    else if t ≤ numKeys r then
      let rot := rotateRight l sep r
      (go rot.1 ((heightOf_rotateRight_left_le l sep r).trans_lt both) q).rebuild
        (borrowCost 1) (fun c => node (ks.set j rot.2.1) ((cs.set j c).set (j+1) rot.2.2))
    else merged q
  | .right q =>
    if t ≤ numKeys r then
      (go r dr q).rebuild ⟨3,1,0⟩ (fun c => node ks (cs.set (j+1) c))
    else if t ≤ numKeys l then
      let rot := rotateLeft l sep r
      (go rot.2.2 ((heightOf_rotateLeft_right_le l sep r).trans_lt both) q).rebuild
        (borrowCost 1) (fun c => node (ks.set j rot.2.1) ((cs.set j rot.1).set (j+1) c))
    else merged q
  | .hit =>
    if t ≤ numKeys l then
      let z := go l dl .last
      ⟨sep, frame ⟨3,1,0⟩ (fun c => node (ks.set j z.key) (cs.set j c)) z.result⟩
    else if t ≤ numKeys r then
      let z := go r dr .first
      ⟨sep, frame ⟨3,1,0⟩ (fun c => node (ks.set j z.key) (cs.set (j+1) c)) z.result⟩
    else merged (.key sep)

/-- Look up a separator and both children. The fallback is unreachable for
every internal node satisfying the B-tree invariant. -/
def visit (t : Nat) (go : Recur (node ks cs)) (b : Branch) (j : Nat) : Reply :=
  match ks[j]?, hl : cs[j]?, hr : cs[j+1]? with
  | some sep, some l, some r => pair t go b j sep l r hl hr
  | _, _, _ => ⟨0, ⟨node ks cs, ⟨3,0,0⟩⟩⟩

def leafKey (ks : List Nat) : Request → Nat
  | .key k => k
  | .first => ks.head!
  | .last => ks.getLast!

def step (t : Nat) (go : Recur (node ks cs)) (q : Request) : Reply :=
  if cs.isEmpty then
    let x := leafKey ks q
    ⟨x, ⟨node (sortedRemove x ks) [], ⟨1,1,0⟩⟩⟩
  else
    match q with
    | .key x =>
      let i := findChild ks x
      if x ∈ ks then visit t go .hit (i - 1)
      else if i = 0 then visit t go (.left q) 0
      else visit t go (.right q) (i - 1)
    | .first => visit t go (.left q) 0
    | .last => visit t go (.right q) (ks.length - 1)

def run (t : Nat) (q : Request) : BTree → Reply
  | node ks cs => step t (ks := ks) (cs := cs) (fun c _ req => run t req c) q
termination_by tr => heightOf tr
decreasing_by assumption

end CLRS.Chapter18.BTree.PageIO.Fused

namespace CLRS.Chapter18.BTree.PageIO

/-- Delete a single occurrence, then contract a one-child empty root. -/
def deleteFused (t x : Nat) (tr : BTree) : Result :=
  let z := Fused.run t (.key x) tr
  frame ⟨1, contractWrite z.result.tree,0⟩ normalizeRoot z.result

end CLRS.Chapter18.BTree.PageIO
