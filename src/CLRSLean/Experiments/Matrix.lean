import CLRSLean.FourthEdition.Chapter_04.Section_04_2_Strassen_Algorithm.PaddedExecution
import CLRSLean.FourthEdition.Chapter_28.Section_28_2_Inverting_Matrices.Execution
import CLRSLean.Experiments.Replay

/-!
# Padded matrix multiplication and pivoted exact solves

Products accept square matrices of any equal size, including zero. Packing and
cropping entries have a separate count from ring arithmetic. Linear systems
use rational arithmetic. A singular input returns a failure and the work
already spent. No bit growth, numeric conditioning or machine time is modeled.
-/

namespace CLRS.Experiments.Linear

open Chapter04.MatrixExecution Chapter28 Matrix

abbrev Square (n : Nat) (R : Type) := Matrix (Fin n) (Fin n) R

variable {n : Nat}

/-- Recover the full nested row listing, including the empty matrix. -/
def rows {R : Type} (a : Square n R) : List (List R) :=
  List.ofFn fun i => List.ofFn (a i)

theorem rows_injective {R : Type} : Function.Injective (rows (n := n) (R := R)) := by
  intro a b h
  simpa [rows, Matrix.ext_iff, funext_iff] using h

/-- The CLI validates row lengths before constructing a matrix. -/
def ofRows (n : Nat) (xs : List (List ℤ)) : Square n ℤ :=
  fun i j => (xs.getD i.val []).getD j.val 0

theorem rows_ofRows (xs : List (List ℤ)) (h : ∀ ys ∈ xs, ys.length = xs.length) :
    rows (ofRows xs.length xs) = xs := by
  apply List.ext_getElem
  · simp [rows]
  intro i _ hi
  have hl := h _ (List.getElem_mem (l := xs) (n := i) hi)
  apply List.ext_getElem
  · simp [rows, hl]
  intro j _ hj
  simp [rows, ofRows, List.getD, hi, List.getElem?_eq_getElem hj]

/-- Multiply by the ordinary eight-subproduct recursion on a padded square. -/
def classical (a b : Square n ℤ) := paddedRun (mulWithCost ℤ) a b

/-- Multiply by Strassen's seven-subproduct recursion with the same padding. -/
def strassen (a b : Square n ℤ) := paddedRun (strassenWithCost ℤ) a b

theorem classical_correct (a b : Square n ℤ) : (classical a b).value = a * b :=
  padded_mul_correct a b

theorem strassen_correct (a b : Square n ℤ) : (strassen a b).value = a * b :=
  padded_strassen_correct a b

/-- The decoded outputs and the input/output copy charges agree. The scalar
arithmetic counts differ even for two-by-two matrices. -/
theorem products_agree (a b : Square n ℤ) :
    rows (classical a b).value = rows (strassen a b).value ∧
    (classical a b).copies = (strassen a b).copies := by
  rw [classical_correct, strassen_correct]
  exact ⟨rfl, by unfold classical strassen paddedRun; split <;> rfl⟩

def classicalCount (n : Nat) : Nat :=
  if n = 0 then 0 else 2 * 8 ^ Nat.clog 2 n - 4 ^ Nat.clog 2 n

def sevenCount (n : Nat) : Nat :=
  if n = 0 then 0 else 7 * 7 ^ Nat.clog 2 n - 6 * 4 ^ Nat.clog 2 n

theorem classical_work (a b : Square n ℤ) :
    (classical a b).work = classicalCount n ∧
    (classical a b).copies ≤ 9 * n ^ 2 ∧
    (classical a b).work ≤ 16 * n ^ 3 := by
  refine ⟨?_, padded_copies_le _ _ _, (padded_mul_bounds _ _).2⟩
  unfold classical paddedRun classicalCount
  split
  · rfl
  · simp only [mulWithCost_work]
    have := mulCount_closed (Nat.clog 2 n)
    omega

theorem strassen_work (a b : Square n ℤ) :
    (strassen a b).work = sevenCount n ∧
    (strassen a b).copies ≤ 9 * n ^ 2 ∧
    ((strassen a b).work : ℝ) ≤ 49 * (n : ℝ) ^ Real.logb 2 7 := by
  refine ⟨?_, padded_copies_le _ _ _, (padded_strassen_bounds _ _).2⟩
  unfold strassen paddedRun sevenCount
  split
  · rfl
  · simp only [strassenWithCost_work]
    have := strassenCount_closed (Nat.clog 2 n)
    omega

/-- One charge for a level of the recursion tree. The leaf level counts
multiplications. Every earlier level counts additions and subtractions. -/
structure Level where
  side : Nat
  nodes : Nat
  charge : Nat
  deriving Repr, DecidableEq

def levels : Nat → Nat → List Level
  | 0, count => [⟨1,count,count⟩]
  | k+1, count => ⟨2^(k+1),count,count*(18*4^k)⟩ :: levels k (count*7)

theorem levels_work (k count : Nat) :
    ((levels k count).map Level.charge).sum = count * strassenCount k := by
  induction k generalizing count with
  | zero => simp [levels, strassenCount]
  | succ k ih =>
    simp only [levels, List.map_cons, List.sum_cons, ih, strassenCount]
    ring

def stages (n : Nat) : List Level := if n = 0 then [] else levels (Nat.clog 2 n) 1

theorem stages_exact (a b : Square n ℤ) :
    ((stages n).map Level.charge).sum = (strassen a b).work := by
  unfold stages strassen paddedRun
  split
  · rfl
  · simp [levels_work, strassenWithCost_work]

/-- The active column and chosen pivot are local to the trailing submatrix.
Assembly work is booked to the corresponding level after a successful return. -/
structure Pivot where
  column : List ℚ
  row : Option Nat
  comparisons : Nat
  elimination : Nat
  assembly : Nat

def Pivot.work (p : Pivot) := p.comparisons + p.elimination + p.assembly

/-- Trace exactly the pivot searches, eliminations and factor assembly of
the Chapter 28 algorithm, including the failed pivot when the input is singular. -/
def factor : (n : Nat) → Square n ℚ → Recorded (LUPExecution n ℚ) Pivot
  | 0, _ => ⟨⟨some ⟨1,1,1⟩,0⟩, []⟩
  | n+1, a =>
    let pivot := findPivotWithCost a
    let column := List.ofFn fun i => a i 0
    match pivot.pivot with
    | none => ⟨⟨none, pivot.comparisons⟩, [⟨column,none,pivot.comparisons,0,0⟩]⟩
    | some p =>
      let b := pivotedMatrix a p.1
      have hb : b 0 0 ≠ 0 := by simpa [b,pivotedMatrix] using p.2
      let d := eliminateWithCost b hb
      let child := factor n (fun i j => d.value i.succ j.succ)
      let charge := pivot.comparisons + d.work + child.result.work
      let event := fun k => Pivot.mk column (some p.1.val) pivot.comparisons d.work k
      match child.result.result with
      | none => ⟨⟨none,charge⟩, event 0 :: child.events⟩
      | some f => ⟨⟨some (assembleLUPFactors b d.value (Equiv.swap 0 p.1) f),charge+n⟩,
          event n :: child.events⟩

theorem factor_erase (a : Square n ℚ) : (factor n a).result = lupDecomposeWithCost n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factor, lupDecomposeWithCost]
    dsimp only
    cases (findPivotWithCost a).pivot
    · rfl
    · dsimp only
      rw [ih]
      split <;> rename_i heq <;> rw [heq]

theorem factor_charges (a : Square n ℚ) :
    ((factor n a).events.map Pivot.work).sum = (factor n a).result.work := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factor]
    dsimp only
    split
    · simp [Pivot.work]
    · split <;> simp only [List.map_cons, List.sum_cons, Pivot.work, ih] <;> omega

/-- Each logged row points to a nonzero entry of the recorded local column.
Failure is possible only when that entire column is zero. -/
def Pivot.valid (p : Pivot) : Prop :=
  match p.row with
  | none => ∀ x ∈ p.column, x = 0
  | some i => ∃ x ≠ 0, p.column[i]? = some x

theorem factor_valid (a : Square n ℚ) : ∀ e ∈ (factor n a).events, Pivot.valid e := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    rw [factor]
    dsimp only
    cases h : (findPivotWithCost a).pivot with
    | none =>
      simp only [List.mem_singleton, forall_eq, Pivot.valid]
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (findPivotWithCost_eq_none a).mp h i
    | some p =>
      dsimp only
      split <;> simp only [List.forall_mem_cons] <;> refine ⟨?_,ih _⟩ <;>
        exact ⟨a p.1 0, p.2, by simp only [List.getElem?_ofFn, p.1.isLt, ↓reduceDIte, Fin.eta]⟩

structure Solve (n : Nat) where
  output : Option (LUPFactors n ℚ × (Fin n → ℚ))
  pivots : List Pivot
  factorWork : Nat
  solveWork : Nat

def Solve.work (r : Solve n) := r.factorWork + r.solveWork

/-- Factor and solve once. A failed pivot prevents both triangular solves. -/
def lup (a : Square n ℚ) (b : Fin n → ℚ) : Solve n :=
  let d := factor n a
  match d.result.result with
  | none => ⟨none,d.events,d.result.work,0⟩
  | some f =>
    let x := lupSolveWithCost f.perm f.lower f.upper b
    ⟨some (f,x.value),d.events,d.result.work,x.work⟩

theorem lup_correct (a : Square n ℚ) (b : Fin n → ℚ) :
    ((lup a b).output = none ↔ a.det = 0) ∧
    ∀ f x, (lup a b).output = some (f,x) →
      f.perm.permMatrix ℚ * a = f.lower * f.upper ∧ a *ᵥ x = b := by
  rw [lup, ← lupDecomposeWithCost_eq_none_iff]
  dsimp only
  rw [factor_erase]
  cases h : (lupDecomposeWithCost n a).result with
  | none => simp
  | some f =>
    refine ⟨by simp, ?_⟩
    intro g x hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl,rfl⟩ := hx
    obtain ⟨hl,hu,he⟩ := lupDecomposeWithCost_sound a f h
    exact ⟨he, lupSolveWithCost_correct he hl hu (lupDecomposeWithCost_upper_diag_ne_zero a f h) b⟩

theorem lup_work (a : Square n ℚ) (b : Fin n → ℚ) :
    let r := lup a b
    (r.pivots.map Pivot.work).sum = r.factorWork ∧
    r.factorWork ≤ 4*n^3 ∧ r.solveWork ≤ 2*n^2 ∧ r.work ≤ 4*n^3 + 2*n^2 := by
  have h := factor_charges a
  rw [factor_erase] at h
  have hc := lupDecomposeWithCost_work_le a
  dsimp only [lup]
  rw [factor_erase]
  split
  · exact ⟨h,hc,Nat.zero_le _, Nat.add_le_add hc (Nat.zero_le _)⟩
  · rename_i f _
    have hs := lupSolveWithCost_work_le f.perm f.lower f.upper b
    exact ⟨h, hc, hs, Nat.add_le_add hc hs⟩

/-- Factor once, then solve against each column of the identity. -/
def inverse (a : Square n ℚ) := inverseWithCost a

theorem inverse_correct (a : Square n ℚ) :
    ((inverse a).1 = none ↔ a.det = 0) ∧
    ∀ b, (inverse a).1 = some b → a * b = 1 ∧ b * a = 1 :=
  ⟨inverseWithCost_eq_none_iff a, fun _ h =>
    ⟨(inverseWithCost_success h).1, (inverseWithCost_success h).2.1⟩⟩

theorem inverse_work (a : Square n ℚ) : (inverse a).2 ≤ 6*n^3 :=
  inverseWithCost_work_le _

end CLRS.Experiments.Linear

namespace CLRS.Experiments.Replay

open Linear Chapter04.MatrixExecution

variable {n : Nat}

private def matrixRow {α : Type} [ToString α] (xs : List α) :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def matrixText {α : Type} [ToString α] (a : Square n α) :=
  "[" ++ String.intercalate ", " ((rows a).map matrixRow) ++ "]"

/-- The traversal of recursion levels is a work breakdown. Its sum is
proved equal to the cost of the actual padded product. -/
def strassenSample (name : String) (a b : Square n ℤ) : Sample :=
  let r := strassen a b
  let first := if n = 0 then Frame.mk "Empty product" [] "Bypass padding and multiplication."
    else Frame.mk "Pad both inputs" [s!"Side {n}",s!"Padded side {paddedSize n}"]
      s!"Padding and cropping account for {r.copies} separate entry copies."
  let levels := (stages n).map fun l =>
    Frame.mk s!"Subproblems of side {l.side}" [s!"Count {l.nodes}",s!"Work {l.charge}"]
      (if l.side = 1 then "Each scalar product costs one multiplication."
       else "Each node prepares ten block sums or differences and combines eight more.")
  let last := Frame.mk "Return the original corner" ((rows r.value).map matrixRow)
    s!"The eight-product recursion gives the same rows with {(classical a b).work} scalar operations."
  ⟨name, s!"A {matrixText a} · B {matrixText b}", matrixText r.value, first :: levels ++ [last],
    exactWork r.work (sevenCount n) "scalar operations"
      (if n = 0 then "0 for the empty square" else "7 · 7ᵏ − 6 · 4ᵏ at depth k = ⌈log₂ n⌉")
      (strassen_work a b).1⟩

def lupSample (name : String) (a : Square n ℚ) (b : Fin n → ℚ) : Sample :=
  let r := lup a b
  let pivots := r.pivots.zipIdx.map fun (e,k) =>
    let choice := match e.row with
      | none => "No nonzero pivot remains."
      | some i => s!"Use local row {i} as pivot."
    Frame.mk s!"Active column at depth {k}" (e.column.map toString)
      s!"{choice} Comparisons {e.comparisons}, elimination {e.elimination}, assembly {e.assembly}."
  let (out, tail) := match r.output with
    | none => ("Singular matrix", [Frame.mk "Stop at failed pivot" [] "Skip both substitutions."])
    | some (f,x) =>
      (s!"x = {matrixRow (List.ofFn x)}", [
        Frame.mk "Apply the row permutation" ((List.ofFn (b ∘ f.perm)).map toString)
          s!"Reorder the right-hand side. The factorization cost {r.factorWork} operations.",
        Frame.mk "Solve the triangular systems" ((List.ofFn x).map toString)
          s!"Forward and backward substitution cost {r.solveWork} field operations."])
  ⟨name, s!"A {matrixText a} · b {matrixRow (List.ofFn b)}", out, pivots ++ tail,
    upper r.work (4*n^3 + 2*n^2) "pivot tests and field operations" "4n³ + 2n²"
      (lup_work a b).2.2.2⟩

def matrixLabs : List Lab := [
  ⟨"strassen", "When does saving a multiplication still require more arithmetic?",
    "These levels summarize the recursion tree. Seven child products replace eight at each internal node, with extra block additions. Cropping preserves every output entry.",
    [strassenSample "Two by two" !![1,2;3,4] !![2,1;1,0],
     strassenSample "Pad three to four" !![1,2,0;0,1,3;4,0,1] !![2,0,1;1,3,0;0,2,4],
     strassenSample "One negative scalar" !![-3] !![7],
     strassenSample "Empty square" (n := 0) 0 0]⟩,
  ⟨"lup", "Does a zero at the top of a column always mean failure?",
    "Each pivot search examines the first column of the active submatrix. Use the first nonzero entry. A column of zeros stops the solve.",
    [lupSample "Swap the leading rows" !![0,1;1,0] ![4,9],
     lupSample "Exact fractions" !![2,1;0,1] ![2,1],
     lupSample "Singular after elimination" !![1,2;2,4] ![3,6],
     lupSample "Three equations" !![2,1,1;4,-6,0;-2,7,2] ![5,-2,9],
     lupSample "Empty system" (n := 0) 0 0]⟩]

end CLRS.Experiments.Replay
