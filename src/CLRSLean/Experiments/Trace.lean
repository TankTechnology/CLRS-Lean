import CLRSLean.FourthEdition.Chapter_02.Section_02_3_Designing_Algorithms.MergeSort.Definitions
import CLRSLean.FourthEdition.Chapter_06.Section_06_4_Heapsort.CostedExecution
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time.MeasuredSelect
import CLRSLean.FourthEdition.Chapter_14.Section_14_4_Longest_Common_Subsequence.Tabulation

/-!
# Execution records for the algorithm experiments

The result includes the chapter's own counters. Erasing the observation list
retains both the answer and those counters. The cost of retaining or rendering
the observations is outside the chapter model.
-/

namespace CLRS.Experiments

structure Recorded (α ε : Type) where
  result : α
  events : List ε

open Probability

structure Draw where
  arity : Nat
  offset : Nat
  deriving DecidableEq, Repr

/-- Observe the actual schedule, including fresh draws in both recursive calls. -/
def recordDraws (s : Schedule) (k : Nat) : Choices α → Recorded α Draw
  | .done x => ⟨x, []⟩
  | .pick n hn next =>
    let i := s k n hn
    let r := recordDraws s (k + 1) (next i)
    ⟨r.result, ⟨n, i⟩ :: r.events⟩

theorem recordDraws_erase (s : Schedule) (k : Nat) (t : Choices α) :
    (recordDraws s k t).result = t.run s k := by
  induction t generalizing k with
  | done => rfl
  | pick n hn next ih => exact ih _ _

open Chapter06

/-- One snapshot after every extraction and heap repair. -/
def heapLoop : Nat → List Nat → Nat → Recorded (List Nat × Nat) (List Nat)
  | 0, xs, _ => ⟨(xs, 0), []⟩
  | _ + 1, xs, 0 => ⟨(xs, 0), []⟩
  | _ + 1, xs, 1 => ⟨(xs, 0), []⟩
  | f + 1, xs, n + 2 =>
    let s := arrayHeapSortStepWithCost xs (n + 2)
    let r := heapLoop f s.1 (n + 1)
    ⟨(r.result.1, s.2 + r.result.2), s.1 :: r.events⟩

theorem heapLoop_erase (f : Nat) (xs : List Nat) (n : Nat) :
    (heapLoop f xs n).result = arrayHeapSortInPlaceLoopWithCost f xs n := by
  induction f generalizing xs n with
  | zero => rfl
  | succ f ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 => simp only [heapLoop, ih, arrayHeapSortInPlaceLoopWithCost]

def heapSort (xs : List Nat) : Recorded (List Nat × Nat) (List Nat) :=
  let b := arrayBuildMaxHeapWithCost xs
  let r := heapLoop (b.1.length - 1) b.1 b.1.length
  ⟨(r.result.1, b.2 + r.result.2), b.1 :: r.events⟩

theorem heapSort_erase (xs : List Nat) :
    (heapSort xs).result = arrayHeapSortInPlaceWithCost xs := by
  simp only [heapSort, heapLoop_erase, arrayHeapSortInPlaceWithCost]

open Chapter09

structure Split where
  rank : Nat
  pivot : Option Nat
  sizes : List Nat
  tests : Nat

/-- The outer path includes the work of each nested pivot computation. -/
def selectLoop : Nat → Nat → List Nat → Recorded (MeasuredSelect.Run (Option Nat)) Split
  | 0, _, _ => ⟨⟨none, 0⟩, []⟩
  | f + 1, k, xs =>
    let m := MeasuredSelect.pivot xs.length xs
    match m.value with
    | none => ⟨m, [⟨k, none, [], m.comparisons⟩]⟩
    | some p =>
      let b := PositionSelect.partition p xs
      let r := if k < b.low.length then selectLoop f k b.low
        else if k < b.low.length + b.equal then ⟨⟨some p, 0⟩, []⟩
        else selectLoop f (k - (b.low.length + b.equal)) b.high
      let spent := m.comparisons + b.comparisons
      ⟨r.result.after spent, ⟨k, some p, [b.low.length, b.equal, b.high.length], spent⟩ :: r.events⟩

theorem selectLoop_erase (f k : Nat) (xs : List Nat) :
    (selectLoop f k xs).result = MeasuredSelect.loop
      (fun ys => MeasuredSelect.pivot ys.length ys) f k xs := by
  induction f generalizing k xs with
  | zero => rfl
  | succ f ih =>
    simp only [selectLoop, MeasuredSelect.loop]
    cases (MeasuredSelect.pivot xs.length xs).value
    · rfl
    · dsimp only; split_ifs <;> simp [ih]

theorem selectLoop_tests (f k : Nat) (xs : List Nat) :
    ((selectLoop f k xs).events.map Split.tests).sum =
      (selectLoop f k xs).result.comparisons := by
  induction f generalizing k xs with
  | zero => rfl
  | succ f ih =>
    simp only [selectLoop]
    split
    · simp
    · split_ifs <;> simp [MeasuredSelect.Run.after, ih]

open Chapter02

/-- Collect the combine results in postorder, including the final merge. -/
def merges : List Nat → Recorded MergeSortExecution (List Nat)
  | [] => ⟨⟨[], 0, 0, 0⟩, []⟩
  | [x] => ⟨⟨[x], 0, 0, 1⟩, []⟩
  | x :: y :: tail =>
    let xs := x :: y :: tail
    let l := merges (xs.take (xs.length / 2))
    let r := merges (xs.drop (xs.length / 2))
    let m := mergeWithCost l.result.value r.result.value
    ⟨⟨m.value, l.result.comparisons + r.result.comparisons + m.comparisons,
        l.result.outputWrites + r.result.outputWrites + m.outputWrites,
        l.result.work + r.result.work + m.outputWrites⟩, l.events ++ r.events ++ [m.value]⟩
termination_by xs => xs.length
decreasing_by all_goals simp_wf; omega

theorem merges_erase (xs : List Nat) : (merges xs).result = mergeSortWithCost xs := by
  induction xs using merges.induct with
  | case1 | case2 => simp [merges, mergeSortWithCost]
  | case3 x y tail xs h₁ h₂ =>
    dsimp only [xs] at h₁ h₂
    simp only [merges, mergeSortWithCost, h₁, h₂]

open Chapter15.LCSTabulation

def lcsRows (xs ys : List Nat) : Recorded Row (List Nat) :=
  match xs with
  | [] => ⟨initial ys, [(initial ys).values]⟩
  | x :: tail =>
    let r := lcsRows tail ys
    let row := nextRow x ys r.result.values
    ⟨⟨row.values, r.result.cells + row.cells⟩, row.values :: r.events⟩

theorem lcsRows_erase (xs ys : List Nat) :
    (lcsRows xs ys).result = execute xs ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [lcsRows, ih, execute]

end CLRS.Experiments
