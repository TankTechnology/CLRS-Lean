import CLRSLean.FourthEdition.Chapter_14.Section_14_4_Longest_Common_Subsequence.Tabulation

/-!
# LCS reconstruction by stored choices

Rows and columns index suffixes of the inputs. Each interior cell records its
score and a link to the chosen predecessor's trace. Ties skip the head of the
first input. A diagonal link carries the symbol to emit. Building a link takes
one constructor and shares the existing tail. The reading pass follows just
the links from the top-left cell, without consulting either length algorithm.

The model counts each table cell (including both boundaries), each followed
link, and each output symbol. Row access uses list heads and tails, with no
position lookup. Equality and arithmetic are primitive. The counts exclude
allocation, reference management, and call-stack costs.
-/

namespace CLRS.Chapter15.LCSTraceback

variable {α : Type u}

/-- The choice stored in a cell, linked to the predecessor's choices. -/
inductive Path (α : Type u) where
  | stop
  | skipLeft (next : Path α)
  | skipRight (next : Path α)
  | diagonal (x : α) (next : Path α)
  deriving Repr

structure Cell (α : Type u) where
  score : Nat
  path : Path α
  deriving Repr

def boundary : Cell α := ⟨0, .stop⟩

/-- Follow one stored link per move. Only diagonal moves add an output. -/
def read : Path α → List α × Nat
  | .stop => ([], 0)
  | .skipLeft p | .skipRight p =>
      let r := read p
      (r.1, r.2 + 1)
  | .diagonal x p =>
      let r := read p
      (x :: r.1, r.2 + 1)

/-- The three neighbors have already been evaluated. -/
def choose [DecidableEq α] (x y : α) (down right diag : Cell α) : Cell α :=
  if x = y then ⟨diag.score + 1, .diagonal x diag.path⟩
  else if down.score ≥ right.score then ⟨down.score, .skipLeft down.path⟩
  else ⟨right.score, .skipRight right.path⟩

structure Row (α : Type u) where
  data : List (Cell α)
  cells : Nat
  deriving Repr

def initial : List α → Row α
  | [] => ⟨[boundary], 1⟩
  | _ :: ys =>
      let rest := initial ys
      ⟨boundary :: rest.data, rest.cells + 1⟩

def nextRow [DecidableEq α] (x : α) : List α → List (Cell α) → Row α
  | [], _ => ⟨[boundary], 1⟩
  | y :: ys, below =>
      let rest := nextRow x ys below.tail
      let c := choose x y (below.headD boundary) (rest.data.headD boundary)
        (below.tail.headD boundary)
      ⟨c :: rest.data, rest.cells + 1⟩

structure Table (α : Type u) where
  rows : List (List (Cell α))
  cells : Nat
  deriving Repr

def build [DecidableEq α] : List α → List α → Table α
  | [], ys =>
      let row := initial ys
      ⟨[row.data], row.cells⟩
  | x :: xs, ys =>
      let t := build xs ys
      let row := nextRow x ys (t.rows.headD [])
      ⟨row.data :: t.rows, t.cells + row.cells⟩

structure Result (α : Type u) where
  seq : List α
  cells : Nat
  moves : Nat
  deriving Repr, DecidableEq

/-- Build the table once, then use its first cell to recover a witness. -/
def execute [DecidableEq α] (xs ys : List α) : Result α :=
  let table := build xs ys
  let trace := read ((table.rows.headD []).headD boundary).path
  ⟨trace.1, table.cells, trace.2⟩

variable [DecidableEq α]

/-- A diagonal consumes two input symbols and charges both a move and a
    cons. A horizontal or vertical step consumes one and charges one move. -/
def Good (xs ys : List α) (c : Cell α) : Prop :=
  c.score = lcsLength xs ys ∧
  (read c.path).1 = lcsReconstruct xs ys ∧
  (read c.path).2 + (read c.path).1.length ≤ xs.length + ys.length

/-- The entire row, including its final boundary cell, has correct links. -/
inductive Valid (xs : List α) : List α → List (Cell α) → Prop where
  | nil : Valid xs [] [boundary]
  | cons {y : α} {ys : List α} {c : Cell α} {cs : List (Cell α)}
      (cell : Good xs (y :: ys) c) (rest : Valid xs ys cs) :
      Valid xs (y :: ys) (c :: cs)

theorem Valid.first {xs ys : List α} {row : List (Cell α)} (h : Valid xs ys row) :
    Good xs ys (row.headD boundary) := by
  cases h with
  | nil => cases xs <;> simp [Good, boundary, read, lcsLength, lcsReconstruct]
  | cons hc _ => exact hc

theorem choose_good {x y : α} {xs ys : List α} {down right diag : Cell α}
    (hd : Good xs (y :: ys) down) (hr : Good (x :: xs) ys right)
    (hg : Good xs ys diag) :
    Good (x :: xs) (y :: ys) (choose x y down right diag) := by
  obtain ⟨ds, dw, db⟩ := hd
  obtain ⟨rs, rwit, rb⟩ := hr
  obtain ⟨gs, gw, gb⟩ := hg
  simp only [Good, choose, ds, rs, lcsLength, lcsReconstruct]
  by_cases he : x = y
  · simp only [if_pos he, read, gs, List.length_cons]
    exact ⟨trivial, congrArg (x :: ·) gw, by omega⟩
  · simp only [if_neg he]
    by_cases h : lcsLength xs (y :: ys) ≥ lcsLength (x :: xs) ys
    · simp only [if_pos h, read, Nat.max_eq_left h, List.length_cons]
      simp only [List.length_cons] at db
      exact ⟨trivial, dw, by omega⟩
    · simp only [if_neg h, read, Nat.max_eq_right (le_of_not_ge h), List.length_cons]
      simp only [List.length_cons] at rb
      exact ⟨trivial, rwit, by omega⟩

theorem initial_valid (ys : List α) : Valid [] ys (initial ys).data := by
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
      exact .cons (by simp [Good, boundary, read, lcsLength, lcsReconstruct]) ih

theorem nextRow_valid (x : α) {xs ys : List α} {below : List (Cell α)}
    (h : Valid xs ys below) : Valid (x :: xs) ys (nextRow x ys below).data := by
  induction h with
  | nil => exact .nil
  | cons hc rest ih =>
      exact .cons (choose_good hc ih.first rest.first) ih

theorem build_valid (xs ys : List α) :
    Valid xs ys ((build xs ys).rows.headD []) := by
  induction xs with
  | nil => exact initial_valid ys
  | cons x xs ih => exact nextRow_valid x ih

omit [DecidableEq α] in
theorem initial_cells (ys : List α) : (initial ys).cells = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [initial, ih]

theorem nextRow_cells (x : α) (ys : List α) (below : List (Cell α)) :
    (nextRow x ys below).cells = ys.length + 1 := by
  induction ys generalizing below with
  | nil => rfl
  | cons y ys ih => simp [nextRow, ih]

theorem build_cells (xs ys : List α) :
    (build xs ys).cells = (xs.length + 1) * (ys.length + 1) := by
  induction xs with
  | nil => simp [build, initial_cells]
  | cons x xs ih =>
      simp only [build, ih, nextRow_cells, List.length_cons]
      ring

/-- The stored choices implement the reference tie rule without recomputation. -/
theorem execute_eq_reconstruct (xs ys : List α) :
    (execute xs ys).seq = lcsReconstruct xs ys :=
  (build_valid xs ys).first.2.1

/-- Correctness, optimality and both costs refer to one reconstruction run. -/
theorem execute_correct (xs ys : List α) :
    let r := execute xs ys
    IsCommonSubsequence xs ys r.seq ∧
    r.seq.length = lcsLengthTabulated xs ys ∧
    (∀ zs, IsCommonSubsequence xs ys zs → zs.length ≤ r.seq.length) ∧
    r.cells = (xs.length + 1) * (ys.length + 1) ∧
    r.moves + r.seq.length ≤ xs.length + ys.length := by
  dsimp only
  have hlen : (execute xs ys).seq.length = lcsLengthTabulated xs ys := by
    rw [execute_eq_reconstruct, lcsReconstruct_length_eq, lcsLengthTabulated_correct]
  refine ⟨?_, hlen, ?_, build_cells xs ys, (build_valid xs ys).first.2.2⟩
  · rw [execute_eq_reconstruct]
    exact lcsReconstruct_common xs ys
  · intro zs hz
    rw [hlen]
    exact lcsLengthTabulated_upper_bound xs ys zs hz

end CLRS.Chapter15.LCSTraceback
