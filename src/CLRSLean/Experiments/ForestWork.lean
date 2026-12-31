import CLRSLean.Experiments.CatalogUnion

/-!
# Counting path compression during execution

The Chapter 19 reference semantics pairs Batteries with a separate path-length
function. Here the same recursion that rewrites each parent returns the count.
The equalities used to transport invariants are proofs, so execution never calls
the reference traversal. One inspection pays for each root, one for each edge
and a further unit pays for a UNION link. Array allocation is outside this model.
-/

namespace CLRS.Chapter21.Analysis.Costed.Fused

open Batteries

/-- Return the compressed array, representative and number of parent rewrites. -/
def compress (s : UnionFind) (x : Fin s.size) : UnionFind.FindAux s.size × Nat :=
  let y := s.arr[x.1].parent
  if h : y = x then
    (⟨s.arr, x, rfl⟩, 0)
  else
    have := Nat.sub_lt_sub_left (s.lt_rankMax x) (s.rank'_lt _ _ h)
    let (r, edges) := compress s ⟨y, s.parent'_lt _ x.2⟩
    (⟨r.s.modify x fun node => { node with parent := r.root }, r.root, by simp [r.size_eq]⟩,
      edges + 1)
termination_by s.rankMax - s.rank x

theorem compress_spec (s : UnionFind) (x : Fin s.size) :
    compress s x = (s.findAux x, findEdges s x) := by
  rw [compress, UnionFind.findAux, findEdges]
  dsimp only
  split
  · rfl
  · rename_i h
    have := Nat.sub_lt_sub_left (s.lt_rankMax x) (s.rank'_lt _ _ h)
    rw [compress_spec s ⟨_, s.parent'_lt _ x.2⟩]
termination_by s.rankMax - s.rank x

abbrev Found (s : UnionFind) :=
  (t : UnionFind) × {_root : Fin t.size // t.size = s.size}

private def pack (s : UnionFind) (x : Fin s.size) (r : UnionFind.FindAux s.size)
    (h : r = s.findAux x) : Found s :=
  { 1.arr := r.s
    1.parentD_lt := by rw [h]; exact (s.find x).1.parentD_lt
    1.rankD_lt := by rw [h]; exact (s.find x).1.rankD_lt
    2.1.val := r.root
    2.1.isLt := show _ < r.s.size by rw [r.size_eq]; exact r.root.2
    2.2 := by simp [UnionFind.size, r.size_eq] }

/-- Both projections share the result of one compression pass. -/
def find (s : UnionFind) (x : Fin s.size) : Found s × Nat :=
  let r := compress s x
  (pack s x r.1 (congrArg Prod.fst (compress_spec s x)), r.2)

theorem find_spec (s : UnionFind) (x : Fin s.size) :
    find s x = (s.find x, findEdges s x) := by
  suffices ∀ (z : UnionFind.FindAux s.size × Nat) (h : z = (s.findAux x, findEdges s x)),
      (pack s x z.1 (congrArg Prod.fst h), z.2) = (s.find x, findEdges s x) from
    this _ (compress_spec s x)
  rintro _ rfl
  rfl

/-- Only the measured value is computational. The expected value appears
exclusively in proof types and is erased by Lean. -/
@[macro_inline] private def consume {α β : Type} {ref : α} (x : α) (h : x = ref)
    (k : (y : α) → y = ref → β) : β := k x h

private theorem consume_eq {α β : Type} {ref : α} (x : α) (h : x = ref)
    (k : (y : α) → y = ref → β) : consume x h k = k ref rfl := by
  subst x
  rfl

/-- The second lookup sees the path compressed by the first, even when x = y. -/
def union (s : UnionFind) (x y : Fin s.size) : UnionFind × Nat :=
  let (⟨a, rx, ex⟩, cx) := find s x
  let j : Fin a.size := ⟨y, by rw [ex]; exact y.2⟩
  consume (find a j) (find_spec a j) fun r eq =>
    let b := r.1.1
    let ry := r.1.2.1
    let joined := b.link ⟨rx, by rw [show b.size = a.size from r.1.2.2]; exact rx.2⟩ ry <| by
      dsimp only [b, ry]
      subst r
      have h := UnionFind.find_root_1 a j j
      rw [← UnionFind.find_root_2] at h
      rw [← h, UnionFind.parent_rootD]
    (joined, cx + r.2 + 3)

theorem union_spec (s : UnionFind) (x y : Fin s.size) :
    union s x y = (s.union x y, unionCost s x y) := by
  unfold union UnionFind.union unionCost
  rw [find_spec]
  dsimp only
  rw [consume_eq]
  rfl

variable {n : Nat}

/-- No rank budget or mass functions need to be constructed at runtime. -/
structure Trace (n : Nat) where
  state : SizedForest n
  cost : Nat
  outputs : List (Option Nat)

def execute (s : SizedForest n) : List (Operation n) → Trace n
  | [] => ⟨s, 0, []⟩
  | .find x :: ops =>
    let i := s.node x
    consume (find s.forest i) (find_spec s.forest i) fun r _ =>
      let t := execute ⟨r.1.1, r.1.2.2.trans s.size_eq⟩ ops
      ⟨t.state, r.2 + 1 + t.cost, some r.1.2.1.1 :: t.outputs⟩
  | .union x y :: ops =>
    let i := s.node x
    let j := s.node y
    consume (union s.forest i j) (union_spec s.forest i j) fun r h =>
      let t := execute ⟨r.1, by subst r; simp [Forest.union_size, s.size_eq]⟩ ops
      ⟨t.state, r.2 + t.cost, none :: t.outputs⟩

def erase (t : Observed.Trace n) : Trace n :=
  ⟨t.result.state.erase, t.result.cost, t.outputs⟩

/-- The compressed state, counter and all intermediate replies agree jointly. -/
theorem execute_spec (m : Machine n) (ops : List (Operation n)) :
    execute m.erase ops = erase (Observed.execute m ops) := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | find x =>
      simp only [execute, consume_eq]
      have h := ih (step m (.find x)).state
      exact congrArg (fun t => Trace.mk t.state (findEdges m.forest (m.node x) + 1 + t.cost)
        (some (m.forest.find (m.node x)).2.1.1 :: t.outputs)) h
    | union x y =>
      simp only [execute, consume_eq]
      exact congrArg (fun t => Trace.mk t.state
        (unionCost m.forest (m.node x) (m.node y) + t.cost) (none :: t.outputs))
        (ih (step m (.union x y)).state)

def initial (n : Nat) : SizedForest n :=
  ⟨Forest.singletonForest n, Forest.singletonForest_size n⟩

theorem execute_bound (ops : List (Operation n)) :
    (execute (initial n) ops).cost ≤ 9 * (ops.length + n) * inverseAckermann n := by
  rw [show initial n = (Machine.initial n).erase from rfl, execute_spec]
  exact Observed.execute_bound ops

theorem execute_refines_spec (ops : List (Operation n)) (a b : Nat) :
    (Forest.partition (execute (initial n) ops).state.forest).sameSet a b ↔
      (runSpec (Partition.discrete : Partition Nat) (ops.map Operation.toSpec)).sameSet a b := by
  rw [show initial n = (Machine.initial n).erase from rfl, execute_spec]
  exact Observed.execute_refines_spec ops a b

end CLRS.Chapter21.Analysis.Costed.Fused
