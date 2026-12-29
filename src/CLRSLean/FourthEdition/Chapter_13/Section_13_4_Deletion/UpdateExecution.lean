import CLRSLean.FourthEdition.Chapter_13.WellFormed

/-!
# Executed costs of functional red-black updates

Insertion and deletion return the updated tree together with a list of work
items. Each search call records its outcome. Strict descent records the
reconstruction or the specific local balancer used at that level. Deletion at
a matching key records a join, and the join records the complete left spine
visited while removing a successor. Both updates repaint the root.

Items are grouped by call site, with each parent's items before its child's.
Each local balancer is a single bounded-depth functional operation. This metric
does not count individual pattern tests, allocations or pointer assignments.
-/

namespace CLRS.Chapter13.RBTree

inductive UpdateStep where
  | stop
  | left
  | right
  | hit
  | join
  | minimum
  | rebuild
  | balanceLeft
  | balanceRight
  | baldL
  | baldR
  | repaint
  deriving Repr, DecidableEq

structure Execution (α : Type) where
  result : α
  steps : List UpdateStep
  deriving Repr, DecidableEq

/-- The total number of work items produced by this invocation and all its callees. -/
def Execution.cost {α : Type} (e : Execution α) : Nat := e.steps.length

private def finish (e : Execution RBTree) : Execution RBTree :=
  ⟨repaintRoot .black e.result, .repaint :: e.steps⟩

/-! ## Insertion -/

def insertFixupCounted (x : Nat) : RBTree → Execution RBTree
  | empty => ⟨node .red empty x empty, [.stop]⟩
  | node c l y r =>
    if x < y then
      let e := insertFixupCounted x l
      if c = .black then ⟨balanceLeft e.result y r, .left :: .balanceLeft :: e.steps⟩
      else ⟨node .red e.result y r, .left :: .rebuild :: e.steps⟩
    else if y < x then
      let e := insertFixupCounted x r
      if c = .black then ⟨balanceRight l y e.result, .right :: .balanceRight :: e.steps⟩
      else ⟨node .red l y e.result, .right :: .rebuild :: e.steps⟩
    else ⟨node c l y r, [.hit]⟩

def insertCounted (x : Nat) (t : RBTree) : Execution RBTree :=
  finish (insertFixupCounted x t)

/-- The previous insertion budget counts exactly all fixup items. -/
theorem insertFixupCounted_spec (x : Nat) (t : RBTree) :
    (insertFixupCounted x t).result = insertFixup x t ∧
      (insertFixupCounted x t).cost = insertCost x t := by
  induction t with
  | empty => exact ⟨rfl, rfl⟩
  | node c l y r ihl ihr =>
    unfold Execution.cost at *
    by_cases h : x < y
    · cases c <;> simp [insertFixupCounted, insertFixup, insertCost, h, ihl] <;> omega
    by_cases h' : y < x
    · cases c <;> simp [insertFixupCounted, insertFixup, insertCost, h, h', ihr] <;> omega
    · simp [insertFixupCounted, insertFixup, insertCost, h, h']

theorem insertCounted_erase (x : Nat) (t : RBTree) :
    (insertCounted x t).result = insert x t := by
  simp [insertCounted, finish, insert, (insertFixupCounted_spec x t).1]

theorem insertCounted_cost (x : Nat) (t : RBTree) :
    (insertCounted x t).cost = insertCost x t + 1 := by
  exact congrArg Nat.succ (insertFixupCounted_spec x t).2

/-! ## Minimum removal and join -/

def splitMinCounted : RBTree → Execution (Nat × RBTree)
  | empty => ⟨(0, empty), [.minimum]⟩
  | node _ empty k r => ⟨(k, r), [.minimum]⟩
  | node _ l k r =>
    let e := splitMinCounted l
    if rootBlack l then
      ⟨(e.result.1, baldL e.result.2 k r), .minimum :: .baldL :: e.steps⟩
    else
      ⟨(e.result.1, node .red e.result.2 k r), .minimum :: .rebuild :: e.steps⟩

def joinCounted (l r : RBTree) : Execution RBTree :=
  if r = empty then ⟨l, [.join]⟩
  else if l = empty then ⟨r, [.join]⟩
  else
    let e := splitMinCounted r
    if rootBlack r then
      ⟨baldR l e.result.1 e.result.2, .join :: .baldR :: e.steps⟩
    else
      ⟨node .red l e.result.1 e.result.2, .join :: .rebuild :: e.steps⟩

theorem splitMinCounted_erase (t : RBTree) :
    (splitMinCounted t).result = splitMin t := by
  induction t with
  | empty => rfl
  | node c l k r ihl _ =>
    cases l with
    | empty => rfl
    | node lc ll lk lr =>
      cases h : rootBlack (node lc ll lk lr) <;>
        simp [splitMinCounted, splitMin, h, ihl]

theorem joinCounted_erase (l r : RBTree) : (joinCounted l r).result = join l r := by
  unfold joinCounted join
  by_cases hr : r = empty
  · simp [hr]
  by_cases hl : l = empty
  · simp [hr, hl]
  cases hb : rootBlack r <;> simp [hr, hl, splitMinCounted_erase]

/-- A nonempty left spine needs one minimum visit per node and one repair
or reconstruction per edge. -/
theorem splitMinCounted_cost_le {t : RBTree} (hne : t ≠ empty) :
    (splitMinCounted t).cost + 1 ≤ 2 * height t := by
  induction t with
  | empty => contradiction
  | node c l k r ihl _ =>
    cases l with
    | empty => simp [Execution.cost, splitMinCounted, height]
    | node lc ll lk lr =>
      have h := ihl (by simp)
      unfold Execution.cost at h ⊢
      rw [height]
      cases hb : rootBlack (node lc ll lk lr) <;>
        simp only [splitMinCounted, hb, Bool.false_eq_true, if_false, if_true, List.length_cons]
        <;> omega

/-- No scan of the left subtree is charged. Only the left spine of
the right subtree contributes recursive work. -/
theorem joinCounted_cost_le (l r : RBTree) : (joinCounted l r).cost ≤ 2 * height r + 1 := by
  by_cases hr : r = empty
  · simp [joinCounted, hr, Execution.cost]
  by_cases hl : l = empty
  · simp [joinCounted, hr, hl, Execution.cost]
  have h := splitMinCounted_cost_le hr
  unfold Execution.cost at h ⊢
  cases hb : rootBlack r <;> simp [joinCounted, hr, hl, hb] <;> omega

/-! ## Deletion -/

def delCounted (x : Nat) : RBTree → Execution RBTree
  | empty => ⟨empty, [.stop]⟩
  | node _ l y r =>
    if x < y then
      let e := delCounted x l
      if rootBlack l then ⟨baldL e.result y r, .left :: .baldL :: e.steps⟩
      else ⟨node .red e.result y r, .left :: .rebuild :: e.steps⟩
    else if y < x then
      let e := delCounted x r
      if rootBlack r then ⟨baldR l y e.result, .right :: .baldR :: e.steps⟩
      else ⟨node .red l y e.result, .right :: .rebuild :: e.steps⟩
    else
      let e := joinCounted l r
      ⟨e.result, .hit :: e.steps⟩

def deleteCounted (x : Nat) (t : RBTree) : Execution RBTree := finish (delCounted x t)

theorem delCounted_erase (x : Nat) (t : RBTree) : (delCounted x t).result = del x t := by
  induction t with
  | empty => rfl
  | node c l y r ihl ihr =>
    rw [delCounted, del]
    by_cases h : x < y
    · cases hl : rootBlack l <;> simp [h, ihl]
    by_cases h' : y < x
    · cases hr : rootBlack r <;> simp [h, h', ihr]
    · simp [h, h', joinCounted_erase]

theorem deleteCounted_erase (x : Nat) (t : RBTree) :
    (deleteCounted x t).result = delete x t := by
  simp [deleteCounted, finish, delete, delCounted_erase]

private theorem delCounted_bounds (x : Nat) (t : RBTree) :
    (delCounted x t).cost ≤ 2 * height t + 1 ∧
      (delCounted x t).cost ≤ 2 * deleteCost x t := by
  induction t with
  | empty => simp [delCounted, deleteCost, Execution.cost, height]
  | node c l y r ihl ihr =>
    have hj := joinCounted_cost_le l r
    unfold Execution.cost at *
    rw [delCounted, height, deleteCost]
    by_cases h : x < y
    · cases hl : rootBlack l <;> simp [h] <;> omega
    by_cases h' : y < x
    · cases hr : rootBlack r <;> simp [h, h'] <;> omega
    · simp [h, h']
      omega

/-- The historical deletion budget dominates the recorded work up to a
factor of two and the final repaint. -/
theorem deleteCounted_cost_le_budget (x : Nat) (t : RBTree) :
    (deleteCounted x t).cost ≤ 2 * deleteCost x t + 1 :=
  Nat.succ_le_succ (delCounted_bounds x t).2

theorem deleteCounted_cost_le (x : Nat) (t : RBTree) :
    (deleteCounted x t).cost ≤ 2 * height t + 2 :=
  Nat.succ_le_succ (delCounted_bounds x t).1

/-! ## Correctness and logarithmic work on the same result -/

theorem insertCounted_correct (x : Nat) {t : RBTree} (h : WellFormed t) :
    WellFormed (insertCounted x t).result ∧
    (∀ q, InTree q (insertCounted x t).result ↔ q = x ∨ InTree q t) ∧
    (insertCounted x t).cost ≤ 4 * Nat.log 2 (size t + 1) + 2 := by
  rw [insertCounted_erase, insertCounted_cost]
  have := height_log_bound t h.redBlackShape
  have := insertCost_le x t
  exact ⟨(insert_correct h).1, (insert_correct h).2, by omega⟩

theorem deleteCounted_correct (x : Nat) {t : RBTree} (h : WellFormed t) :
    WellFormed (deleteCounted x t).result ∧
    (∀ q, InTree q (deleteCounted x t).result ↔ InTree q t ∧ q ≠ x) ∧
    (deleteCounted x t).cost ≤ 4 * Nat.log 2 (size t + 1) + 2 := by
  rw [deleteCounted_erase]
  have := height_log_bound t h.redBlackShape
  have := deleteCounted_cost_le x t
  exact ⟨(delete_correct h).1, (delete_correct h).2, by omega⟩

end CLRS.Chapter13.RBTree
