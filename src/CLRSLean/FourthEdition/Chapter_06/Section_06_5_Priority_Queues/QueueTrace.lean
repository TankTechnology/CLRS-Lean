import CLRSLean.FourthEdition.Chapter_06.Section_06_4_Heapsort.CostedExecution
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.ActivePrefix
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.Insert

/-!
# A costed max-priority queue interpreter

The active prefix represents a bag of keys. Index-based commands read the
current layout before changing one occurrence. Failure leaves both the bag
and every backing cell untouched. An extraction or deletion keeps all older
inactive cells at their old indices. Insertion shifts the suffix by one.

Only nonempty control frames of bubbling and heapifying are charged. Each
budget uses the live size immediately before its command, so an error never
forces later commands to assume a successful update.
-/

namespace CLRS.Chapter06.QueueTrace

structure State where
  cells : List Nat
  size : Nat
  deriving DecidableEq, Repr

def State.Valid (s : State) : Prop := ArrayMaxHeap s.cells s.size

def State.active (s : State) := s.cells.take s.size

inductive Command where
  | insert (key : Nat)
  | increase (i key : Nat)
  | maximum
  | extract
  | delete (i : Nat)
  deriving DecidableEq, Repr

inductive Reply where
  | failed
  | changed
  | key (x : Nat)
  deriving DecidableEq, Repr

structure Outcome where
  after : State
  reply : Reply
  deriving DecidableEq, Repr

structure Step where
  result : Outcome
  up : Nat
  down : Nat
  deriving DecidableEq, Repr

def failed (s : State) : Step := ⟨⟨s,.failed⟩,0,0⟩

def checked (s : State) : Command → Outcome
  | .insert x =>
    match arrayHeapInsert? s.cells s.size x with
    | some (a,n) => ⟨⟨a,n⟩,.changed⟩
    | none => ⟨s,.failed⟩
  | .increase i x =>
    match arrayHeapIncreaseKey? s.cells s.size i x with
    | some a => ⟨⟨a,s.size⟩,.changed⟩
    | none => ⟨s,.failed⟩
  | .maximum =>
    match arrayHeapMaximum? s.cells s.size with
    | some x => ⟨s,.key x⟩
    | none => ⟨s,.failed⟩
  | .extract =>
    match arrayHeapExtractMax? s.cells s.size with
    | some (x,a,n) => ⟨⟨a,n⟩,.key x⟩
    | none => ⟨s,.failed⟩
  | .delete i =>
    match arrayHeapDelete? s.cells s.size i with
    | some (x,a,n) => ⟨⟨a,n⟩,.key x⟩
    | none => ⟨s,.failed⟩

private def up (s : State) (i x : Nat) :=
  arrayHeapIncreaseKeyBubbleUpFuelWithCost i (s.cells.set i x) s.size i

private def down (s : State) :=
  let k := s.size - 1
  maxHeapifyFuelWithCost k (swapAt s.cells 0 k) k 0

/-- Deletion first raises a key to the current maximum, then removes the
root. If the raised key ties the root, bag cancellation removes one copy. -/
def step (s : State) : Command → Step
  | .insert x =>
    match arrayHeapInsertWithCost? s.cells s.size x with
    | some ((a,n),c) => ⟨⟨⟨a,n⟩,.changed⟩,c,0⟩
    | none => failed s
  | .increase i x =>
    if i < s.size ∧ s.size ≤ s.cells.length ∧ valAt s.cells i ≤ x then
      let r := up s i x
      ⟨⟨⟨r.1,s.size⟩,.changed⟩,r.2,0⟩
    else failed s
  | .maximum => ⟨checked s .maximum,0,0⟩
  | .extract =>
    if 0 < s.size ∧ s.size ≤ s.cells.length then
      let r := down s
      ⟨⟨⟨r.1,s.size-1⟩,.key (valAt s.cells 0)⟩,0,r.2⟩
    else failed s
  | .delete i =>
    if i < s.size ∧ s.size ≤ s.cells.length ∧ valAt s.cells i ≤ valAt s.cells 0 then
      let r := up s i (valAt s.cells 0)
      let d := down ⟨r.1,s.size⟩
      ⟨⟨⟨d.1,s.size-1⟩,.key (valAt s.cells i)⟩,r.2,d.2⟩
    else failed s

theorem step_erase (s : State) (c : Command) : (step s c).result = checked s c := by
  cases c with
  | maximum => rfl
  | insert x =>
    rw [step, checked, ← arrayHeapInsertWithCost?_result]
    cases arrayHeapInsertWithCost? s.cells s.size x <;> rfl
  | increase i x =>
    simp only [step, checked, arrayHeapIncreaseKey?, up, arrayHeapIncreaseKeyBubbleUpFuelWithCost_result]
    split <;> rfl
  | extract =>
    by_cases h : 0 < s.size ∧ s.size ≤ s.cells.length
    · simp [step, checked, h, arrayHeapExtractMax?, down, maxHeapifyFuelWithCost_result,
        valAt_eq_getElem _ (h.1.trans_le h.2)]
    · rw [step, if_neg h, checked, arrayHeapExtractMax?, dif_neg h]
      rfl
  | delete i =>
    by_cases h : i < s.size ∧ s.size ≤ s.cells.length ∧ valAt s.cells i ≤ valAt s.cells 0
    · have hn := Nat.zero_lt_of_lt h.1
      simp [step, checked, h, arrayHeapDelete?, arrayHeapIncreaseKey?, arrayHeapExtractMax?,
        up, down, arrayHeapIncreaseKeyBubbleUpFuelWithCost_result,
        arrayHeapIncreaseKeyBubbleUpFuel_length, hn, maxHeapifyFuelWithCost_result]
    · rw [step, if_neg h, checked, arrayHeapDelete?]
      by_cases hi : i < s.size ∧ s.size ≤ s.cells.length
      · rw [dif_pos hi, arrayHeapIncreaseKey?, dif_neg h]
        rfl
      · rw [dif_neg hi]
        rfl

/-- One logarithmic allowance per active controller. -/
def budget (n : Nat) : Command → Nat
  | .insert _ => Nat.log 2 (n+1) + 1
  | .increase .. => Nat.log 2 n + 1
  | .maximum => 0
  | .extract => Nat.log 2 (n-1) + 1
  | .delete _ => (Nat.log 2 n + 1) + (Nat.log 2 (n-1) + 1)

private theorem down_bound (s : State) : (down s).2 ≤ Nat.log 2 (s.size - 1) + 1 := by
  unfold down
  cases h : s.size - 1 with
  | zero => simp [maxHeapifyFuelWithCost]
  | succ k => exact maxHeapifyFuelWithCost_cost_le_log _ _ _ _ (Nat.succ_pos _)

private theorem up_bound (s : State) (i x : Nat) (hi : i < s.size) :
    (up s i x).2 ≤ Nat.log 2 s.size + 1 :=
  (arrayHeapIncreaseKeyBubbleUpFuelWithCost_cost_le_log _ _ _ _).trans
    (Nat.add_le_add_right (Nat.log_mono_right hi) _)

theorem step_bound (s : State) (c : Command) :
    (step s c).up + (step s c).down ≤ budget s.size c := by
  cases c with
  | maximum => exact le_rfl
  | insert x =>
    by_cases h : s.size ≤ s.cells.length
    · simpa [step, budget, arrayHeapInsertWithCost?, h, List.length_take_of_le h] using
        arrayHeapInsertWithCost_cost_le_log (s.cells.take s.size) x
    · simp [step, arrayHeapInsertWithCost?, h, failed]
  | increase i x =>
    simp only [step, budget]
    split
    · rename_i h
      exact up_bound s i x h.1
    · exact Nat.zero_le _
  | extract =>
    simp only [step, budget]
    split
    · simpa using down_bound s
    · exact Nat.zero_le _
  | delete i =>
    simp only [step, budget]
    split
    · rename_i h
      exact Nat.add_le_add (up_bound s i _ h.1) (down_bound ⟨_,s.size⟩)
    · exact Nat.zero_le _

def legal (s : State) : Command → Prop
  | .insert _ => True
  | .increase i x => i < s.size ∧ valAt s.cells i ≤ x
  | .maximum | .extract => 0 < s.size
  | .delete i => i < s.size

/-- The returned key is present and no smaller than any active key. -/
def top (s : State) (x : Nat) : Prop := x ∈ s.active ∧ ∀ y ∈ s.active, y ≤ x

private theorem top_root {s : State} (hv : s.Valid) (hn : 0 < s.size) :
    top s (valAt s.cells 0) := by
  have hl := hv.heapSize_le_length
  constructor
  · exact List.mem_take_iff_getElem.mpr
      ⟨0, by omega, (valAt_eq_getElem _ (hn.trans_le hl)).symm⟩
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hy
    rw [← valAt_eq_getElem]
    exact hv.valAt_le_root (by omega)

/-- An update is specified by a permutation of the active keys and an
exact list equality beyond the relevant boundary. -/
def effect (s : State) (r : Outcome) : Command → Prop
  | .insert x =>
    r.reply = .changed ∧ r.after.size = s.size + 1 ∧
    r.after.active.Perm (x :: s.active) ∧ r.after.cells.drop r.after.size = s.cells.drop s.size
  | .increase i x =>
    r.reply = .changed ∧ r.after.size = s.size ∧
    r.after.active.Perm (s.active.set i x) ∧ r.after.cells.drop s.size = s.cells.drop s.size
  | .maximum => r.after = s ∧ ∃ x, r.reply = .key x ∧ top s x
  | .extract =>
    ∃ x, r.reply = .key x ∧ top s x ∧ r.after.size + 1 = s.size ∧
    (x :: r.after.active).Perm s.active ∧ r.after.cells.drop s.size = s.cells.drop s.size
  | .delete i =>
    r.reply = .key (valAt s.cells i) ∧ r.after.size + 1 = s.size ∧
    (valAt s.cells i :: r.after.active).Perm s.active ∧ r.after.cells.drop s.size = s.cells.drop s.size

private theorem success {s : State} (hv : s.Valid) (c : Command) (hl : legal s c) :
    (checked s c).after.Valid ∧ effect s (checked s c) c := by
  have hn := hv.heapSize_le_length
  cases c with
  | insert x =>
    let b := arrayHeapInsert (s.cells.take s.size) x ++ s.cells.drop s.size
    have hrun : arrayHeapInsert? s.cells s.size x = some (b, s.size + 1) :=
      (arrayHeapInsert?_eq_some_iff _ _ _ _ _).mpr ⟨hn,rfl,rfl⟩
    obtain ⟨_,_,_,hh,hp,ht⟩ := arrayHeapInsert?_state_correct hv hrun
    rw [checked, hrun]
    refine ⟨hh,rfl,rfl,?_,ht⟩
    change (b.take (s.size+1)).Perm (x :: s.cells.take s.size)
    apply (List.perm_append_right_iff (s.cells.drop s.size)).mp
    rw [List.cons_append, List.take_append_drop, ← ht, List.take_append_drop]
    exact hp
  | increase i x =>
    obtain ⟨a,hr,hh,hp,ht⟩ := arrayHeapIncreaseKey?_active_correct hv hl.1 hl.2
    rw [checked, hr]
    exact ⟨hh,rfl,rfl,hp,ht⟩
  | maximum =>
    have h : 0 < s.size := hl
    rw [checked, arrayHeapMaximum?, dif_pos ⟨h,hn⟩, ← valAt_eq_getElem]
    exact ⟨hv,rfl,_,rfl,top_root hv h⟩
  | extract =>
    obtain ⟨a,k,hr,hk,hh,hp,ht,_⟩ := arrayHeapExtractMax?_active_correct hv hl
    rw [checked, hr]
    exact ⟨hh,_,rfl,top_root hv hl,hk,hp,ht⟩
  | delete i =>
    obtain ⟨a,k,hr,hk,hh,hp,ht⟩ := arrayHeapDelete?_active_correct hv hl
    rw [checked, hr]
    exact ⟨hh,rfl,hk,hp,ht⟩

theorem failure {s : State} (hv : s.Valid) (c : Command) (h : ¬ legal s c) :
    step s c = failed s := by
  have hn := hv.heapSize_le_length
  cases c <;> simp [step, failed, checked, arrayHeapMaximum?, legal, hn] at h ⊢
  all_goals simp_all

def Spec (s : State) (c : Command) (r : Step) : Prop :=
  r.result.after.Valid ∧ (legal s c → effect s r.result c) ∧
    (¬legal s c → r = failed s)

theorem step_correct {s : State} (hv : s.Valid) (c : Command) : Spec s c (step s c) := by
  by_cases hl : legal s c
  · obtain ⟨hh,he⟩ := success hv c hl
    exact ⟨by rw [step_erase]; exact hh, fun _ => by rw [step_erase]; exact he,
      fun hn => (hn hl).elim⟩
  · rw [failure hv c hl]
    exact ⟨hv, fun hp => (hl hp).elim, fun _ => rfl⟩

structure Run where
  finalState : State
  steps : List Step
  upFrames : Nat
  downFrames : Nat

def run (s : State) : List Command → Run
  | [] => ⟨s,[],0,0⟩
  | c :: cs =>
    let first := step s c
    let rest := run first.result.after cs
    ⟨rest.finalState, first :: rest.steps, first.up + rest.upFrames,
      first.down + rest.downFrames⟩

def checkedTrace (s : State) : List Command → List Outcome
  | [] => []
  | c :: cs =>
    let out := checked s c
    out :: checkedTrace out.after cs

theorem run_erase (s : State) (cs : List Command) :
    (run s cs).steps.map Step.result = checkedTrace s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [run, checkedTrace, List.map_cons, step_erase, ih]

def allowance (s : State) : List Command → Nat
  | [] => 0
  | c :: cs => budget s.size c + allowance (checked s c).after cs

/-- Every recorded transition starts at the preceding state. -/
def Matches (s : State) : List Command → List Step → State → Prop
  | [], [], last => last = s
  | c :: cs, r :: rs, last => Spec s c r ∧ Matches r.result.after cs rs last
  | _, _, _ => False

theorem run_correct {s : State} (hv : s.Valid) (cs : List Command) :
    let r := run s cs
    Matches s cs r.steps r.finalState ∧ r.finalState.Valid ∧
      r.upFrames + r.downFrames ≤ allowance s cs := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,hv,le_rfl⟩
  | cons c cs ih =>
    have h := step_correct hv c
    obtain ⟨hm,hl,hb⟩ := ih h.1
    refine ⟨⟨h,hm⟩, hl, ?_⟩
    simp only [run, allowance, ← step_erase]
    have := step_bound s c
    omega

end CLRS.Chapter06.QueueTrace
