import CLRSLean.Experiments.Updates

/-!
# Constructor counts inside red-black repairs

A call to {name}`CLRS.Chapter13.RBTree.node` contributes one, including an
intermediate recoloring whose result is immediately rebalanced. Passing
a subtree through unchanged costs zero. The branch-sensitive counts refine
the chapter update procedures. They describe the functional source program,
independently of storage reuse by a compiler.
-/

namespace CLRS.Experiments.Updates.RedBlack

open Chapter13 RBTree

/-- Output of building a subtree, paired with its constructor count. -/
structure Built where
  tree : RBTree
  nodes : ℕ
  deriving Repr, DecidableEq

/-- Existing subtrees can be reused without constructing their nodes. -/
def reuse (t : RBTree) : Built := ⟨t,0⟩

/-- The only counted constructor. Its operands already include their own work. -/
def build (c : Color) (l : Built) (k : ℕ) (r : Built) : Built :=
  ⟨node c l.tree k r.tree, l.nodes + r.nodes + 1⟩

/-- Include prior work when a local repair has inspected its input tree. -/
def Built.after (b : Built) (n : ℕ) : Built := ⟨b.tree,n + b.nodes⟩

/-- Repainting an empty tree needs no constructor. -/
def paint (c : Color) : RBTree → Built
  | .empty => reuse .empty
  | .node _ l k r => build c (reuse l) k (reuse r)

private theorem paint_spec (c : Color) (t : RBTree) :
    (paint c t).tree = repaintRoot c t ∧ (paint c t).nodes ≤ 1 := by
  cases t <;> simp [paint,repaintRoot,build,reuse]

/-- Insertion after left descent rebuilds either one node or three. -/
def fixLeft (l : RBTree) (y : ℕ) (r : RBTree) : Built :=
  match l with
  | node .red (node .red a w b) x c | node .red a w (node .red b x c) =>
    build .red (build .black (reuse a) w (reuse b)) x (build .black (reuse c) y (reuse r))
  | _ => build .black (reuse l) y (reuse r)

/-- Symmetric right-side insertion repair. -/
def fixRight (l : RBTree) (y : ℕ) (r : RBTree) : Built :=
  match r with
  | node .red (node .red b x c) z d | node .red b x (node .red c z d) =>
    build .red (build .black (reuse l) y (reuse b)) x (build .black (reuse c) z (reuse d))
  | _ => build .black (reuse l) y (reuse r)

private theorem fixLeft_spec (l : RBTree) (k : ℕ) (r : RBTree) :
    (fixLeft l k r).tree = balanceLeft l k r ∧ (fixLeft l k r).nodes ≤ 3 := by
  unfold fixLeft balanceLeft
  split <;> simp_all [build,reuse]

private theorem fixRight_spec (l : RBTree) (k : ℕ) (r : RBTree) :
    (fixRight l k r).tree = balanceRight l k r ∧ (fixRight l k r).nodes ≤ 3 := by
  unfold fixRight balanceRight
  split <;> simp_all [build,reuse]

/-- Repair a left deficit, charging any nested repaint and balance. -/
def deficitLeft : RBTree → ℕ → RBTree → Built
  | node .red a x b,k,r => build .red (build .black (reuse a) x (reuse b)) k (reuse r)
  | l,k,node .black c y d =>
    let sibling := build .red (reuse c) y (reuse d)
    (fixRight l k sibling.tree).after sibling.nodes
  | l,k,node .red (node .black c y d) z e =>
    let child := paint .red e
    build .red (build .black (reuse l) k (reuse c)) y ((fixRight d z child.tree).after child.nodes)
  | l,k,r => build .red (reuse l) k (reuse r)

/-- Repair a right deficit, including the symmetric nested cases. -/
def deficitRight : RBTree → ℕ → RBTree → Built
  | l,k,node .red c y d => build .red (reuse l) k (build .black (reuse c) y (reuse d))
  | node .black a x b,k,r =>
    let sibling := build .red (reuse a) x (reuse b)
    (fixLeft sibling.tree k r).after sibling.nodes
  | node .red a x (node .black c y d),k,r =>
    let child := paint .red a
    build .red ((fixLeft child.tree x c).after child.nodes) y (build .black (reuse d) k (reuse r))
  | l,k,r => build .red (reuse l) k (reuse r)

private theorem deficitLeft_spec (l : RBTree) (k : ℕ) (r : RBTree) :
    (deficitLeft l k r).tree = baldL l k r ∧ (deficitLeft l k r).nodes ≤ 6 := by
  unfold deficitLeft baldL
  split
  · simp_all [build,reuse]
  · rename_i c y d _
    have h := fixRight_spec l k (node .red c y d)
    simp_all [build,reuse,Built.after]
    omega
  · rename_i c y d z e _
    have h := fixRight_spec d z (repaintRoot .red e)
    have hp := paint_spec .red e
    simp only [build,reuse,Built.after,hp.1,h.1,true_and]
    omega
  · simp_all [build,reuse]

private theorem deficitRight_spec (l : RBTree) (k : ℕ) (r : RBTree) :
    (deficitRight l k r).tree = baldR l k r ∧ (deficitRight l k r).nodes ≤ 6 := by
  unfold deficitRight baldR
  split
  · simp_all [build,reuse]
  · rename_i a x b _
    have h := fixLeft_spec (node .red a x b) k r
    simp_all [build,reuse,Built.after]
    omega
  · rename_i a x c y d _
    have h := fixLeft_spec (repaintRoot .red a) x c
    have hp := paint_spec .red a
    simp only [build,reuse,Built.after,hp.1,h.1,true_and]
    omega
  · simp_all [build,reuse]

/-- Execute insertion down the same search path as the chapter code. -/
def insertPath (x : ℕ) : RBTree → Built
  | .empty => build .red (reuse .empty) x (reuse .empty)
  | .node c l y r =>
    if x < y then
      let b := insertPath x l
      if c = .black then (fixLeft b.tree y r).after b.nodes
      else build .red b y (reuse r)
    else if y < x then
      let b := insertPath x r
      if c = .black then (fixRight l y b.tree).after b.nodes
      else build .red (reuse l) y b
    else build c (reuse l) y (reuse r)

private theorem insertPath_spec (x : ℕ) (t : RBTree) :
    (insertPath x t).tree = (insertFixupCounted x t).result ∧
    (insertPath x t).nodes ≤ 3 * (insertFixupCounted x t).cost := by
  induction t with
  | empty => simp [insertPath,build,reuse,insertFixupCounted,Execution.cost]
  | node c l y r il ir =>
    have hl := fixLeft_spec (insertFixupCounted x l).result y r
    have hr := fixRight_spec l y (insertFixupCounted x r).result
    unfold Execution.cost at *
    rw [insertPath,insertFixupCounted]
    split_ifs <;> simp only [build,reuse,Built.after,List.length_cons,List.length_nil,
      il.1,ir.1,hl.1,hr.1,true_and] <;> omega

/-- Walk the successor path and rebuild only the visited spine. -/
def minimumPath : RBTree → ℕ × Built
  | .empty => (0,reuse .empty)
  | .node _ .empty k r => (k,reuse r)
  | .node _ l k r =>
    let p := minimumPath l
    if rootBlack l then (p.1,(deficitLeft p.2.tree k r).after p.2.nodes)
    else (p.1,build .red p.2 k (reuse r))

private theorem minimumPath_spec (t : RBTree) :
    (minimumPath t).1 = (splitMinCounted t).result.1 ∧
    (minimumPath t).2.tree = (splitMinCounted t).result.2 ∧
    (minimumPath t).2.nodes ≤ 3 * (splitMinCounted t).cost := by
  induction t with
  | empty => simp [minimumPath,splitMinCounted,reuse]
  | node c l y r il _ =>
    cases l with
    | empty => simp [minimumPath,splitMinCounted,reuse]
    | node a u z v =>
      have hl := deficitLeft_spec (splitMinCounted (node a u z v)).result.2 y r
      unfold Execution.cost at *
      rw [minimumPath,splitMinCounted] <;> try (intro he; contradiction)
      split_ifs <;> simp only [build,reuse,Built.after,List.length_cons,
        il.1,il.2.1,hl.1,true_and] <;> omega

/-- Joining reuses a sole child, or removes a successor and repairs its side. -/
def joinPath (l r : RBTree) : Built :=
  if r = empty then reuse l else if l = empty then reuse r else
    let p := minimumPath r
    if rootBlack r then (deficitRight l p.1 p.2.tree).after p.2.nodes
    else build .red (reuse l) p.1 p.2

private theorem joinPath_spec (l r : RBTree) :
    (joinPath l r).tree = (joinCounted l r).result ∧
    (joinPath l r).nodes ≤ 3 * (joinCounted l r).cost := by
  have hr := deficitRight_spec l (splitMinCounted r).result.1 (splitMinCounted r).result.2
  have ih := minimumPath_spec r
  unfold Execution.cost at *
  unfold joinPath joinCounted
  split_ifs <;> simp only [build,reuse,Built.after,List.length_cons,
    ih.1,ih.2.1,hr.1,true_and] <;> omega

/-- Follow the search and successor paths, including all nested deletion repairs. -/
def deletePath (x : ℕ) : RBTree → Built
  | .empty => reuse .empty
  | .node _ l y r =>
    if x < y then
      let b := deletePath x l
      if rootBlack l then (deficitLeft b.tree y r).after b.nodes
      else build .red b y (reuse r)
    else if y < x then
      let b := deletePath x r
      if rootBlack r then (deficitRight l y b.tree).after b.nodes
      else build .red (reuse l) y b
    else joinPath l r

private theorem deletePath_spec (x : ℕ) (t : RBTree) :
    (deletePath x t).tree = (delCounted x t).result ∧
    (deletePath x t).nodes ≤ 3 * (delCounted x t).cost := by
  induction t with
  | empty => simp [deletePath,delCounted,reuse]
  | node c l y r il ir =>
    have hl := deficitLeft_spec (delCounted x l).result y r
    have hr := deficitRight_spec l y (delCounted x r).result
    have hj := joinPath_spec l r
    unfold Execution.cost at *
    rw [deletePath,delCounted]
    split_ifs <;> simp only [build,reuse,Built.after,List.length_cons,
      il.1,ir.1,hl.1,hr.1,hj.1,true_and] <;> omega

/-- The final blackening is included in both updates. -/
def finish (b : Built) := (paint .black b.tree).after b.nodes

/-- Dictionary operations with constructor counts. Queries reuse the input. -/
def buildStep (t : RBTree) : Command → Step RBTree
  | .insert x =>
    let b := finish (insertPath x t)
    ⟨b.tree,none,b.nodes⟩
  | .erase x =>
    let b := finish (deletePath x t)
    ⟨b.tree,none,b.nodes⟩
  | .contains x => ⟨t,some (probe x t).1,0⟩

/-- For every input, including malformed trees, erasing constructor counts
recovers the same tree and reply. Two descent items cover the most
expensive local repair, which constructs at most six nodes. -/
theorem buildStep_spec (t : RBTree) (c : Command) :
    (buildStep t c).state = (step t c).state ∧
    (buildStep t c).reply = (step t c).reply ∧
    (buildStep t c).work ≤ 3 * (step t c).work := by
  cases c with
  | contains x => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | insert x =>
    have h := insertPath_spec x t
    have hp := paint_spec .black (insertFixupCounted x t).result
    simp only [buildStep,finish,Built.after,h.1,hp.1,step]
    refine ⟨rfl,trivial,?_⟩
    change _ ≤ 3 * ((insertFixupCounted x t).cost + 1)
    omega
  | erase x =>
    have h := deletePath_spec x t
    have hp := paint_spec .black (delCounted x t).result
    simp only [buildStep,finish,Built.after,h.1,hp.1,step]
    refine ⟨rfl,trivial,?_⟩
    change _ ≤ 3 * ((delCounted x t).cost + 1)
    omega

end CLRS.Experiments.Updates.RedBlack
