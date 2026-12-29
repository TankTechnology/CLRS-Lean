import CLRSLean.FourthEdition.Chapter_02.Section_02_1_Insertion_Sort
import CLRSLean.FourthEdition.Chapter_02.Section_02_2_Analyzing_Algorithms

/-!
# Insertion sort in textbook execution order

Keep the sorted prefix reversed so the rightmost key is the first one
inspected. A shift carries that key past the recursive insertion point.
The final guard either compares a key or discovers the left boundary.
The outer loop skips the first element and emits an event for each
remaining input key. This is an immutable model of the line counts.
-/

namespace CLRS.Chapter02.InsertionTrace

structure Event where
  tests : Nat
  comparisons : Nat
  shifts : Nat
  boundary : Bool
  deriving DecidableEq, Repr

def Event.valid (e : Event) : Prop :=
  e.tests = e.shifts + 1 ∧ e.tests = e.comparisons + e.boundary.toNat

def Event.shift (e : Event) : Event :=
  ⟨e.tests + 1, e.comparisons + 1, e.shifts + 1, e.boundary⟩

def scan (x : Nat) : List Nat → List Nat × Event
  | [] => ([x], ⟨1,0,0,true⟩)
  | y :: ys =>
    if x < y then
      let r := scan x ys
      (y :: r.1, r.2.shift)
    else (x :: y :: ys, ⟨1,1,0,false⟩)

theorem scan_valid (x : Nat) (ys : List Nat) : (scan x ys).2.valid := by
  induction ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    rw [scan]
    split
    · obtain ⟨h₁,h₂⟩ := ih
      simp only [Event.valid, Event.shift]
      omega
    · exact ⟨rfl,rfl⟩

theorem scan_perm (x : Nat) (ys : List Nat) : (scan x ys).1.Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [scan]
    split
    · exact (ih.cons y).trans (.swap _ _ _)
    · exact .refl _

private theorem scan_ordered (x : Nat) {ys : List Nat} (h : ys.Pairwise (· ≥ ·)) :
    (scan x ys).1.Pairwise (· ≥ ·) := by
  induction ys with
  | nil => simp [scan]
  | cons y ys ih =>
    obtain ⟨hy,hs⟩ := List.pairwise_cons.mp h
    rw [scan]
    split
    · rename_i hxy
      refine .cons (fun z hz => ?_) (ih hs)
      rcases List.mem_cons.mp ((scan_perm x ys).mem_iff.mp hz) with rfl | hz
      · exact hxy.le
      · exact hy z hz
    · rename_i hxy
      refine .cons (fun z hz => ?_) h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_of_not_gt hxy
      · exact le_trans (hy z hz) (Nat.le_of_not_gt hxy)

structure Result where
  output : List Nat
  trace : List Event

def loop (acc : List Nat) : List Nat → Result
  | [] => ⟨acc.reverse, []⟩
  | x :: xs =>
    let step := scan x acc
    let rest := loop step.1 xs
    ⟨rest.output, step.2 :: rest.trace⟩

def run : List Nat → Result
  | [] => ⟨[],[]⟩
  | x :: xs => loop [x] xs

private theorem loop_output (acc xs : List Nat) (ha : acc.Pairwise (· ≥ ·)) :
    (loop acc xs).output.Pairwise (· ≤ ·) ∧ (loop acc xs).output.Perm (acc ++ xs) := by
  induction xs generalizing acc with
  | nil =>
    simp only [loop, List.append_nil]
    exact ⟨List.pairwise_reverse.mpr ha, List.reverse_perm _⟩
  | cons x xs ih =>
    obtain ⟨ho,hp⟩ := ih _ (scan_ordered x ha)
    exact ⟨ho, hp.trans (((scan_perm x acc).append_right xs).trans List.perm_middle.symm)⟩

private theorem pairwise_of_ordered {xs : List Nat} (h : Ordered xs) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (ordered_allLe_tail h) (ih (ordered_tail h))

theorem run_correct (xs : List Nat) : (run xs).output = insertionSort xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨ho,hp⟩ := loop_output [x] xs (by simp)
    exact List.Perm.eq_of_pairwise' ho (pairwise_of_ordered (insertionSort_sorted _))
      (hp.trans (insertionSort_perm _).symm)

private theorem loop_trace (acc xs : List Nat) :
    (loop acc xs).trace.length = xs.length ∧ ∀ e ∈ (loop acc xs).trace, e.valid := by
  induction xs generalizing acc with
  | nil => simp [loop]
  | cons x xs ih =>
    obtain ⟨hl,hv⟩ := ih (scan x acc).1
    simp only [loop, List.length_cons, hl, true_and, List.forall_mem_cons]
    exact ⟨scan_valid x acc,hv⟩

theorem run_trace (xs : List Nat) :
    (run xs).trace.length = xs.length - 1 ∧ ∀ e ∈ (run xs).trace, e.valid := by
  cases xs with
  | nil => simp [run]
  | cons x xs => exact loop_trace [x] xs

/-- Convert textbook index i into zero-based trace position i − 2. -/
def testsAt (xs : List Nat) (i : Nat) : Nat :=
  ((run xs).trace[i - 2]?.map Event.tests).getD 0

def counts (xs : List Nat) : InsertionSortLineCounts :=
  let t := (run xs).trace
  let s := (t.map Event.shifts).sum
  ⟨xs.length, t.length, t.length, (t.map Event.tests).sum, s, s, t.length⟩

private theorem trace_sum (xs : List Nat) (f : Event → Nat) (g : Nat → Nat)
    (h : ∀ e ∈ (run xs).trace, g e.tests = f e) :
    (∑ i ∈ Finset.range (xs.length - 1), g (testsAt xs (i+2))) =
      ((run xs).trace.map f).sum := by
  rw [← (run_trace xs).1, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) ?_)
  intro i hi hj
  have hl : i < (run xs).trace.length := by simpa using hi
  simp only [List.getElem_ofFn, List.getElem_map, testsAt, Nat.add_sub_cancel,
    List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
  exact h _ (List.getElem_mem _)

theorem line_counts (xs : List Nat) :
    counts xs = insertionSortLineCounts xs.length (testsAt xs) := by
  have ht := trace_sum xs Event.tests id (fun _ _ => rfl)
  have hs := trace_sum xs Event.shifts (· - 1) (fun e he => by
    rw [((run_trace xs).2 e he).1, Nat.add_sub_cancel])
  simp only [id_eq] at ht
  simp only [counts, insertionSortLineCounts, insertionSortWhileTestSum,
    insertionSortBodyIterationSum, (run_trace xs).1, ht, hs]

theorem running_time (xs : List Nat) (c : InsertionSortLineCosts) :
    c.evaluate (counts xs) = insertionSortRunningTime c xs.length (testsAt xs) := by
  rw [line_counts, insertionSortRunningTime]

private theorem loop_sorted (acc xs : List Nat) (hn : acc ≠ [])
    (hp : ∀ x ∈ acc, ∀ y ∈ xs, x ≤ y) (hs : xs.Pairwise (· ≤ ·)) :
    (loop acc xs).trace = List.replicate xs.length ⟨1,1,0,false⟩ := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    have hstep : scan x acc = (x :: acc, ⟨1,1,0,false⟩) := by
      cases acc with
      | nil => contradiction
      | cons y ys => rw [scan, if_neg (hp y List.mem_cons_self x List.mem_cons_self).not_gt]
    simp only [loop, hstep, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    refine ih _ (by simp) ?_ ht
    intro y hy z hz
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx z hz
    · exact hp y hy z (List.mem_cons_of_mem _ hz)

theorem sorted_trace (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (run xs).trace = List.replicate (xs.length - 1) ⟨1,1,0,false⟩ := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp h
    exact loop_sorted [x] xs (by simp) (by simpa using hx) ht

def fullScan (n : Nat) : Event := ⟨n+1,n,n,true⟩

private theorem scan_all (x : Nat) (acc : List Nat) (h : ∀ y ∈ acc, x < y) :
    (scan x acc).2 = fullScan acc.length := by
  induction acc with
  | nil => rfl
  | cons y ys ih =>
    simp only [scan, if_pos (h y List.mem_cons_self), ih (fun z hz =>
      h z (List.mem_cons_of_mem _ hz))]
    rfl

private theorem loop_descending (acc xs : List Nat)
    (hp : ∀ x ∈ acc, ∀ y ∈ xs, x > y) (hs : xs.Pairwise (· > ·)) :
    (loop acc xs).trace = (List.range' acc.length xs.length).map fullScan := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    have hstep := scan_all x acc (fun y hy => hp y hy x List.mem_cons_self)
    simp only [loop, hstep, List.length_cons, List.range'_succ, List.map_cons,
      List.cons.injEq, true_and]
    rw [ih _ _ ht, (scan_perm x acc).length_eq, List.length_cons]
    intro y hy z hz
    rcases List.mem_cons.mp ((scan_perm x acc).mem_iff.mp hy) with rfl | hy
    · exact hx z hz
    · exact hp y hy z (List.mem_cons_of_mem _ hz)

theorem descending_trace (xs : List Nat) (h : xs.Pairwise (· > ·)) :
    (run xs).trace = (List.range' 1 (xs.length - 1)).map fullScan := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp h
    exact loop_descending [x] xs (by simpa using hx) ht

end CLRS.Chapter02.InsertionTrace
