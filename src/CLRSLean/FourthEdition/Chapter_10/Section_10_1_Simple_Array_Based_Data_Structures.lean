import Mathlib

/-!
# CLRS Section 10.1 - Stacks and queues

This section models stacks and queues both as functional lists and, matching the
fourth-edition §10.1 "simple array-based data structures" interface, as
array-backed stacks and queues with a top/head/tail pointer, overflow and
underflow handling, and circular wrap-around.  The list model captures the
textbook algebra; the array model captures the bounded-storage reading while
still deferring a concrete RAM execution layer.

Main results:

- Theorem {lit}`pop_push`: popping after pushing returns the pushed element and
  the old stack.
- Theorem {lit}`dequeue_enqueue_empty`: enqueueing into an empty queue then
  dequeueing returns that element.
- Theorem {lit}`dequeue_enqueue_nonempty`: enqueueing at the back of a nonempty
  queue does not change the next dequeued front element.
- Theorem {lit}`arrayPop_arrayPush`: popping immediately after pushing an
  array-backed stack returns the pushed element and restores the top pointer.
- Theorem {lit}`arrayDequeue_arrayEnqueue_empty`: enqueueing into an empty
  array-backed circular queue and then dequeueing returns the enqueued element.
- Theorem {lit}`arrayPush_overflow` / {lit}`arrayPop_empty` /
  {lit}`arrayEnqueue_overflow` / {lit}`arrayDequeue_empty`: array overflow and
  underflow are reported as {lit}`none`.

Status: {lit}`proved` for functional-list LIFO/FIFO, valid array-pointer
transitions, and all finite circular queue traces. {lit}`ArrayQueue.trace_correct`
relates every reply and the final contents to a bounded FIFO with one reserved slot.

Deferred refinements: RAM execution, pointer mutation, and memory costs.
-/

namespace CLRS
namespace Chapter10

/-! ## Stacks -/

/-- A functional stack is a list whose head is the stack top. -/
abbrev Stack (α : Type u) := List α

/-- The empty stack. -/
def emptyStack : Stack α :=
  []

/-- Push an element onto the top of a stack. -/
def push (x : α) (s : Stack α) : Stack α :=
  x :: s

/-- Pop the top element from a stack, returning {lit}`none` on underflow. -/
def pop : Stack α → Option (α × Stack α)
  | [] => none
  | x :: xs => some (x, xs)

/-- Popping immediately after pushing recovers the pushed element and old stack. -/
theorem pop_push (x : α) (s : Stack α) :
    pop (push x s) = some (x, s) := by
  rfl

/-- Popping the empty stack reports underflow. -/
theorem pop_empty : pop (emptyStack : Stack α) = none := by
  rfl

/-- Pushing increases stack length by one. -/
theorem length_push (x : α) (s : Stack α) :
    (push x s).length = s.length + 1 := by
  simp [push]

/-! ## Queues -/

/-- A functional queue is a list whose head is the dequeue front. -/
abbrev Queue (α : Type u) := List α

/-- The empty queue. -/
def emptyQueue : Queue α :=
  []

/-- Enqueue an element at the back of the queue. -/
def enqueue (x : α) (q : Queue α) : Queue α :=
  q ++ [x]

/-- Dequeue the front element, returning {lit}`none` on underflow. -/
def dequeue : Queue α → Option (α × Queue α)
  | [] => none
  | x :: xs => some (x, xs)

/-- Dequeueing the empty queue reports underflow. -/
theorem dequeue_empty : dequeue (emptyQueue : Queue α) = none := by
  rfl

/-- Enqueueing into an empty queue and then dequeueing returns that element. -/
theorem dequeue_enqueue_empty (x : α) :
    dequeue (enqueue x emptyQueue) = some (x, emptyQueue) := by
  rfl

/--
If a queue is already nonempty, enqueueing at the back does not change the next
front element to be dequeued.
-/
theorem dequeue_enqueue_nonempty (front x : α) (rest : List α) :
    dequeue (enqueue x (front :: rest)) = some (front, rest ++ [x]) := by
  rfl

/-- Enqueueing increases queue length by one. -/
theorem length_enqueue (x : α) (q : Queue α) :
    (enqueue x q).length = q.length + 1 := by
  simp [enqueue]

/-! ## Array-backed stacks and queues -/

/-- A bounded array is modeled as a total indexed function; unwritten slots take a
junk value.  This is the functional interface of the fourth-edition §10.1 array,
deferring RAM storage to a later execution model. -/
abbrev ArrayStore (α : Type u) := Nat → α

/-- Read the element stored at index {lit}`i` of an array. -/
def arrayRead (A : ArrayStore α) (i : Nat) : α := A i

/-- Write {lit}`x` at index {lit}`i`, leaving every other index unchanged. -/
def arrayWrite (i : Nat) (x : α) (A : ArrayStore α) : ArrayStore α :=
  Function.update A i x

/-- Reading immediately after writing returns the written value. -/
theorem arrayRead_arrayWrite_same (i : Nat) (x : α) (A : ArrayStore α) :
    arrayRead (arrayWrite i x A) i = x := by
  simp [arrayRead, arrayWrite]

/-- Writing at one index leaves every other index unchanged. -/
theorem arrayRead_arrayWrite_other {i j : Nat} (h : j ≠ i) (x : α) (A : ArrayStore α) :
    arrayRead (arrayWrite i x A) j = arrayRead A j := by
  simp [arrayRead, arrayWrite, h]

/-- An array-backed stack of capacity {lit}`n`: a store together with a top
pointer and its capacity bound.  Elements occupy slots `0..top-1` with the stack
top at index `top-1` (CLRS §10.1). -/
structure ArrayStack (α : Type u) where
  store : ArrayStore α
  top : Nat
  capacity : Nat

/-- Legal raw stack state: occupied slots fit within the capacity. Zero-capacity
stacks are valid exactly when empty. -/
def ArrayStack.Valid (s : ArrayStack α) : Prop := s.top ≤ s.capacity

/-- Construct an empty stack over any supplied backing store. -/
def ArrayStack.empty (capacity : Nat) (store : ArrayStore α) : ArrayStack α :=
  ⟨store, 0, capacity⟩

/-- Every empty stack satisfies its pointer bound, including capacity zero. -/
theorem ArrayStack.empty_valid (capacity : Nat) (store : ArrayStore α) :
    (ArrayStack.empty capacity store).Valid := Nat.zero_le _

/-- PUSH onto an array-backed stack: write at the current top and advance the top
pointer; returns {lit}`none` on overflow when the stack is already full. -/
def arrayPush (x : α) (s : ArrayStack α) : Option (ArrayStack α) :=
  if s.top < s.capacity then
    some { store := arrayWrite s.top x s.store, top := s.top + 1, capacity := s.capacity }
  else
    none

/-- POP from an array-backed stack: return the top element and the stack with the
top pointer lowered; returns {lit}`none` on underflow when the stack is empty. -/
def arrayPop (s : ArrayStack α) : Option (α × ArrayStack α) :=
  if s.top = 0 then
    none
  else
    let t := s.top - 1
    some (arrayRead s.store t, { store := s.store, top := t, capacity := s.capacity })

/-- Popping immediately after pushing (on a non-full stack) returns the pushed
element and restores the top pointer; the freed slot keeps its value. -/
theorem arrayPop_arrayPush (x : α) (s : ArrayStack α) (h : s.top < s.capacity) :
    (arrayPush x s).bind (fun s' => arrayPop s') =
      some (x, { store := arrayWrite s.top x s.store, top := s.top, capacity := s.capacity }) := by
  unfold arrayPush arrayPop
  simp [h, arrayRead, arrayWrite]

/-- Popping an empty array-backed stack reports underflow. -/
theorem arrayPop_empty (f : Nat → α) (n : Nat) :
    arrayPop ({ store := f, top := 0, capacity := n } : ArrayStack α) = none := by
  simp [arrayPop]

/-- Pushing onto a full array-backed stack reports overflow. -/
theorem arrayPush_overflow (x : α) (s : ArrayStack α) (h : s.top = s.capacity) :
    arrayPush x s = none := by
  simp [arrayPush, h]

/-- An array-backed circular queue of capacity {lit}`n`: a store with `head` and
`tail` pointers (CLRS §10.1).  Following the textbook, the array holds at most
`n-1` elements: the queue is empty when `head = tail` and full when
`head = (tail + 1) mod n`, with indices wrapping around. -/
structure ArrayQueue (α : Type u) where
  store : ArrayStore α
  head : Nat
  tail : Nat
  capacity : Nat

/-- Legal circular-queue state. One slot is reserved to distinguish full from
empty, so a valid capacity-one queue has no usable storage slots. -/
def ArrayQueue.Valid (q : ArrayQueue α) : Prop :=
  0 < q.capacity ∧ q.head < q.capacity ∧ q.tail < q.capacity

instance (q : ArrayQueue α) : Decidable q.Valid :=
  inferInstanceAs (Decidable (0 < q.capacity ∧ q.head < q.capacity ∧ q.tail < q.capacity))

/-- Construct an empty raw queue; positive capacity makes it valid. -/
def ArrayQueue.empty (capacity : Nat) (store : ArrayStore α) : ArrayQueue α :=
  ⟨store, 0, 0, capacity⟩

/-- Empty circular queues are valid precisely for positive capacity. -/
theorem ArrayQueue.empty_valid (capacity : Nat) (store : ArrayStore α)
    (hcapacity : 0 < capacity) : (ArrayQueue.empty capacity store).Valid :=
  ⟨hcapacity, hcapacity, hcapacity⟩

/-- ENQUEUE: write at the tail and advance the tail (wrapping around); returns
{lit}`none` on overflow or an invalid raw state, including zero capacity. -/
def arrayEnqueue (x : α) (q : ArrayQueue α) : Option (ArrayQueue α) :=
  if q.Valid then
    if q.head = (q.tail + 1) % q.capacity then
      none
    else
      some { store := arrayWrite q.tail x q.store, head := q.head,
             tail := (q.tail + 1) % q.capacity, capacity := q.capacity }
  else none

/-- DEQUEUE: read at the head and advance the head (wrapping around); returns
{lit}`none` on underflow or an invalid raw state. -/
def arrayDequeue (q : ArrayQueue α) : Option (α × ArrayQueue α) :=
  if q.Valid then
    if q.head = q.tail then
      none
    else
      some (arrayRead q.store q.head,
            { store := q.store, head := (q.head + 1) % q.capacity,
              tail := q.tail, capacity := q.capacity })
  else none

/-- Enqueueing into an empty array-backed queue and then dequeueing returns the
enqueued element; the resulting head and tail are equal again after the dequeue. -/
theorem arrayDequeue_arrayEnqueue_empty (x : α) (n : Nat) (f : Nat → α) (hn : 1 < n) :
    (arrayEnqueue x { store := f, head := 0, tail := 0, capacity := n }).bind
        (fun q' => arrayDequeue q') =
      some (x, { store := arrayWrite 0 x f, head := 1 % n, tail := 1 % n, capacity := n }) := by
  unfold arrayEnqueue arrayDequeue
  simp [ArrayQueue.Valid, hn, show 0 < n by omega, Nat.mod_eq_of_lt, arrayRead, arrayWrite]

/-- Dequeueing an empty array-backed queue reports underflow. -/
theorem arrayDequeue_empty (f : Nat → α) (n : Nat) :
    arrayDequeue ({ store := f, head := 0, tail := 0, capacity := n } : ArrayQueue α) = none := by
  simp [arrayDequeue]

/-- Enqueueing into a full array-backed queue reports overflow. -/
theorem arrayEnqueue_overflow (x : α) (q : ArrayQueue α)
    (h : q.head = (q.tail + 1) % q.capacity) :
    arrayEnqueue x q = none := by
  simp [arrayEnqueue, h]

/-- Enqueueing advances the tail pointer, wrapping modulo the capacity. -/
theorem arrayEnqueue_tail_wraps (x : α) (q : ArrayQueue α)
    (hq : q.Valid) (h : q.head ≠ (q.tail + 1) % q.capacity) :
    (arrayEnqueue x q).map (fun q' => q'.tail) = some ((q.tail + 1) % q.capacity) := by
  simp [arrayEnqueue, hq, h]


/-! ## Validity and safe raw-state handling -/

/-- A successful push stays within capacity and preserves that capacity. -/
theorem arrayPush_preserves_valid {x : α} {s s' : ArrayStack α}
    (h : arrayPush x s = some s') : s'.Valid ∧ s'.capacity = s.capacity := by
  unfold arrayPush at h
  split at h
  · simp only [Option.some.injEq] at h
    subst s'
    constructor
    · dsimp [ArrayStack.Valid]
      omega
    · rfl
  · simp at h

/-- Popping a valid stack preserves validity and capacity. -/
theorem arrayPop_preserves_valid {s s' : ArrayStack α} {x : α}
    (hs : s.Valid) (h : arrayPop s = some (x, s')) :
    s'.Valid ∧ s'.capacity = s.capacity := by
  unfold arrayPop at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    dsimp [ArrayStack.Valid] at hs ⊢
    omega

/-- Invalid raw queues cannot accept an element. -/
theorem arrayEnqueue_invalid (x : α) (q : ArrayQueue α) (hq : ¬ q.Valid) :
    arrayEnqueue x q = none := by simp [arrayEnqueue, hq]

/-- Invalid raw queues cannot produce an element. -/
theorem arrayDequeue_invalid (q : ArrayQueue α) (hq : ¬ q.Valid) :
    arrayDequeue q = none := by simp [arrayDequeue, hq]

/-- Zero-capacity queues reject every enqueue, independently of pointer values. -/
theorem arrayEnqueue_zero_capacity (x : α) (q : ArrayQueue α) (h : q.capacity = 0) :
    arrayEnqueue x q = none :=
  arrayEnqueue_invalid x q (by simp [ArrayQueue.Valid, h])

/-- Zero-capacity queues reject every dequeue, independently of pointer values. -/
theorem arrayDequeue_zero_capacity (q : ArrayQueue α) (h : q.capacity = 0) :
    arrayDequeue q = none :=
  arrayDequeue_invalid q (by simp [ArrayQueue.Valid, h])

/-- Successful enqueue preserves legal pointers and the capacity. The validity
check also guarantees that its write occurs at an in-range tail index. -/
theorem arrayEnqueue_preserves_valid {x : α} {q q' : ArrayQueue α}
    (h : arrayEnqueue x q = some q') : q'.Valid ∧ q'.capacity = q.capacity := by
  unfold arrayEnqueue at h
  split at h
  next hq =>
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst q'
      exact ⟨⟨hq.1, hq.2.1, Nat.mod_lt _ hq.1⟩, rfl⟩
  · simp at h

/-- Successful dequeue preserves legal pointers and the capacity. -/
theorem arrayDequeue_preserves_valid {q q' : ArrayQueue α} {x : α}
    (h : arrayDequeue q = some (x, q')) : q'.Valid ∧ q'.capacity = q.capacity := by
  unfold arrayDequeue at h
  split at h
  next hq =>
    split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨⟨hq.1, Nat.mod_lt _ hq.1, hq.2.2⟩, rfl⟩
  · simp at h

/-- Every successful enqueue uses a valid input state and an in-range write. -/
theorem arrayEnqueue_valid_input {x : α} {q q' : ArrayQueue α}
    (h : arrayEnqueue x q = some q') : q.Valid := by
  by_contra hq
  simp [arrayEnqueue, hq] at h

/-- Every successful dequeue reads a valid input state. -/
theorem arrayDequeue_valid_input {q q' : ArrayQueue α} {x : α}
    (h : arrayDequeue q = some (x, q')) : q.Valid := by
  by_contra hq
  simp [arrayDequeue, hq] at h

/-! ## Circular queue traces -/

namespace ArrayQueue

variable {α : Type*}

/-- The occupied arc ends just before the tail. One slot stays free. -/
def count (q : ArrayQueue α) : Nat :=
  if q.head ≤ q.tail then q.tail - q.head else q.capacity - q.head + q.tail

/-- Logical order ignores stale cells outside the occupied arc. -/
def contents (q : ArrayQueue α) : List α :=
  (List.range q.count).map fun i => q.store ((q.head + i) % q.capacity)

@[simp] theorem contents_length (q : ArrayQueue α) : q.contents.length = q.count := by
  simp [contents]

@[simp] theorem contents_empty (n : Nat) (f : ArrayStore α) :
    (empty n f).contents = [] := by simp [contents, count, empty]

private theorem wrap {i n : Nat} (h : i < n + n) :
    i % n = if i < n then i else i - n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

variable {q : ArrayQueue α}

theorem count_lt (h : q.Valid) : q.count < q.capacity := by
  unfold Valid at h
  unfold count
  split <;> omega

theorem full_iff (h : q.Valid) :
    q.head = (q.tail + 1) % q.capacity ↔ ¬ q.contents.length + 1 < q.capacity := by
  simp only [contents_length, count]
  unfold Valid at h
  rw [wrap (by omega)]
  split_ifs <;> omega

private theorem append_cell (h : q.Valid) (x : α)
    (ok : q.head ≠ (q.tail + 1) % q.capacity) :
    (ArrayQueue.mk (arrayWrite q.tail x q.store) q.head
      ((q.tail + 1) % q.capacity) q.capacity).contents = q.contents ++ [x] := by
  have lt := count_lt h
  unfold Valid at h
  have tail : (q.head + q.count) % q.capacity = q.tail := by
    rw [wrap (by omega)]
    unfold count
    split_ifs <;> omega
  have len : (ArrayQueue.mk (arrayWrite q.tail x q.store) q.head
      ((q.tail + 1) % q.capacity) q.capacity).count = q.count + 1 := by
    simp only [count]
    rw [wrap (by omega)] at ok ⊢
    split_ifs at * <;> omega
  unfold contents
  rw [len, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil, tail, arrayWrite, Function.update_self]
  refine congrArg (· ++ [x]) (List.map_congr_left fun i hi => ?_)
  have ilt := List.mem_range.mp hi
  apply Function.update_of_ne
  rw [wrap (by omega)]
  unfold count at ilt
  split_ifs at * <;> omega

private theorem drop_cell (h : q.Valid) (ok : q.head ≠ q.tail) :
    q.contents = q.store q.head ::
      (ArrayQueue.mk q.store ((q.head + 1) % q.capacity) q.tail q.capacity).contents := by
  unfold Valid at h
  have len : q.count =
      (ArrayQueue.mk q.store ((q.head + 1) % q.capacity) q.tail q.capacity).count + 1 := by
    simp only [count]
    rw [wrap (by omega)]
    split_ifs <;> omega
  unfold contents
  rw [len, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, Nat.mod_eq_of_lt h.2.1, Function.comp_def, Nat.mod_add_mod,
    Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

/-- Queue requests and observable replies. Rejection leaves the queue intact. -/
inductive Request (α : Type*) where
  | put (x : α)
  | get
  deriving DecidableEq

inductive Reply (α : Type*) where
  | accepted
  | value (x : α)
  | rejected
  deriving DecidableEq

def step (q : ArrayQueue α) : Request α → Reply α × ArrayQueue α
  | .put x => match arrayEnqueue x q with
    | none => (.rejected, q)
    | some q' => (.accepted, q')
  | .get => match arrayDequeue q with
    | none => (.rejected, q)
    | some (x, q') => (.value x, q')

def listStep (capacity : Nat) (xs : List α) : Request α → Reply α × List α
  | .put x => if xs.length + 1 < capacity then (.accepted, xs ++ [x]) else (.rejected, xs)
  | .get => match xs with
    | [] => (.rejected, [])
    | x :: rest => (.value x, rest)

theorem step_correct (h : q.Valid) (a : Request α) :
    (q.step a).2.Valid ∧ (q.step a).2.capacity = q.capacity ∧
    ((q.step a).1, (q.step a).2.contents) = listStep q.capacity q.contents a := by
  cases a with
  | put x =>
    simp only [step, arrayEnqueue, h, ↓reduceIte, listStep]
    by_cases full : q.head = (q.tail + 1) % q.capacity
    · simp only [full, (full_iff h).mp full, ↓reduceIte]
      exact ⟨h, trivial, trivial⟩
    · have free := not_not.mp (mt (full_iff h).mpr full)
      simp only [if_neg full, if_pos free]
      exact ⟨⟨h.1, h.2.1, Nat.mod_lt _ h.1⟩, trivial,
        congrArg (fun xs => (Reply.accepted, xs)) (append_cell h x full)⟩
  | get =>
    simp only [step, arrayDequeue, h, ↓reduceIte, listStep]
    by_cases emptyQ : q.head = q.tail
    · have he : q.contents = [] := by simp [contents, count, emptyQ]
      simp only [if_pos emptyQ, he]
      exact ⟨h, trivial, trivial⟩
    · simp only [if_neg emptyQ, drop_cell h emptyQ]
      exact ⟨⟨h.1, Nat.mod_lt _ h.1, h.2.2⟩, trivial, rfl⟩

/-- Run every request, including requests following an overflow or underflow. -/
def trace {σ : Type*} (next : σ → Request α → Reply α × σ) (s : σ) :
    List (Request α) → List (Reply α) × σ
  | [] => ([], s)
  | a :: as =>
    let (r, s') := next s a
    let (rs, last) := trace next s' as
    (r :: rs, last)

/-- Any valid circular queue refines the bounded FIFO over a whole request trace. -/
theorem trace_correct (h : q.Valid) (ops : List (Request α)) :
    let out := trace step q ops
    out.2.Valid ∧ out.2.capacity = q.capacity ∧
      (out.1, out.2.contents) = trace (listStep q.capacity) q.contents ops := by
  induction ops generalizing q with
  | nil => exact ⟨h, rfl, rfl⟩
  | cons a as ih =>
    obtain ⟨hv, hc, hs⟩ := step_correct h a
    obtain ⟨hv', hc', hs'⟩ := ih hv
    refine ⟨hv', hc'.trans hc, ?_⟩
    rw [hc] at hs'
    simp only [trace, ← hs, ← hs']
end ArrayQueue

end Chapter10
end CLRS

/-!
## Related proofs and executions

* [Bounded stack responses](CLRSLean/FourthEdition/Chapter_10/Section_10_1_Simple_Array_Based_Data_Structures/StackTrace/)
-/
