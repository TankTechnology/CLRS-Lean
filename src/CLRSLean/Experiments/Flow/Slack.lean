import CLRSLean.Experiments.Flow.Tree

/-!
# Exact column slacks

Every integer entry embeds in the chapter slack table. Both scans choose
the first minimum, even when all costs tie. Refresh evaluates a single new
candidate for each column that survives the alternating-tree update.
-/

namespace CLRS.Experiments.Assignment

open Chapter26 AssignmentProblem AssignmentProblem.Problem

variable {V : Type} [Fintype V] [LinearOrder V]
variable {P : Input V} {y : V → ℤ} {M : Matching V P.G}

structure Cell (V : Type) where
  col : V
  parent : V
  gap : ℤ

noncomputable def Cell.real (c : Cell V) : Hungarian.Entry V := ⟨c.col,c.parent,c.gap⟩

abbrev Table (V : Type) := List (Cell V)

def scan (best : Cell V) : Table V → Cell V
  | [] => best
  | c :: tail => scan (if c.gap < best.gap then c else best) tail

omit [Fintype V] [LinearOrder V] in
theorem scan_eq (best : Cell V) (es : Table V) :
    (scan best es).real = (Hungarian.scan best.real (es.map Cell.real)).1 := by
  induction es generalizing best with
  | nil => rfl
  | cons e es ih =>
    rw [scan,ih]
    simp only [List.map_cons,Hungarian.scan,Cell.real,Int.cast_lt]
    split <;> rfl

def choose : (es : Table V) → es ≠ [] → Cell V
  | e :: es,_ => scan e es

omit [Fintype V] [LinearOrder V] in
theorem choose_eq (es : Table V) (hne : es ≠ []) :
    (choose es hne).real =
    (Hungarian.select (es.map Cell.real) (by simpa using hne)).1 := by
  match es with
  | e :: tail => exact scan_eq e tail

def gap (P : Input V) (y : V → ℤ) (u r : V) := P.w u r - (y u + y r)

theorem gap_eq (u r : V) : (gap P y u r : ℝ) = P.model.slack (labels y) u r := by
  simp [gap,Input.model,slack,labels]

def seed (P : Input V) (y : V → ℤ) (u : V) :=
  (P.G.R.sort (· ≤ ·)).map (fun r => Cell.mk r u (gap P y u r))

theorem seed_valid (u : V) (hu : u ∈ P.G.L) (free : M.IsUnmatchedLeft u) :
    Hungarian.Valid (first (P := P) (y := y) u hu free) ((seed P y u).map Cell.real) := by
  have h := Hungarian.seed_valid (P := P.model) (labels y) M u hu free
  simp only [Hungarian.seed,Hungarian.evaluate_eq] at h
  simp only [seed,List.map_map,Function.comp_def,Cell.real,gap_eq]
  exact h

def refresh (P : Input V) (y : V → ℤ) (δ : ℤ) (u : V) (e : Cell V) :=
  let candidate := gap P y u e.col
  let old := e.gap - δ
  if candidate < old then Cell.mk e.col u candidate else Cell.mk e.col e.parent old

theorem refresh_eq (δ : ℤ) (u : V) (e : Cell V) :
    (refresh P y δ u e).real =
    Hungarian.refresh P.model (labels y) δ u e.real := by
  unfold refresh Hungarian.refresh
  simp only [Cell.real,← gap_eq,← Int.cast_sub,Int.cast_lt]
  split <;> simp

def update (P : Input V) (y : V → ℤ) (δ : ℤ) (u r : V) (es : Table V) :=
  (es.filter fun e => decide (e.col ≠ r)).map (refresh P y δ u)

theorem update_eq (δ : ℤ) (u r : V) (es : Table V) :
    (update P y δ u r es).map Cell.real =
    (Hungarian.update P.model (labels y) δ u r (es.map Cell.real)).1 := by
  simp only [update,Hungarian.update,Hungarian.evaluate_eq,List.filter_map,List.map_map,
    Function.comp_def,refresh_eq]
  rfl

variable {t : Tree P y M} {es : Table V}

abbrev Valid (t : Tree P y M) (es : Table V) := Hungarian.Valid t (es.map Cell.real)

theorem nonempty (h : Valid t es) : es ≠ [] := by simpa using h.nonempty

theorem pivot (h : Valid t es) (hy : P.model.Feasible (labels y)) :
    let e := choose es (nonempty h)
    let y' := shift y e.gap t.S t.T
    P.model.Feasible (labels y') ∧ e.parent ∈ t.S ∧ e.col ∈ P.G.R ∧ e.col ∉ t.T ∧
      P.model.Tight (labels y') e.parent e.col := by
  have z := h.pivot hy
  rw [← choose_eq es (nonempty h)] at z
  dsimp only
  rw [shifted P]
  exact z

theorem tight (t : Tree P y M) (δ : ℤ) (h : P.model.IsTightMatching (labels y) M) :
    P.model.IsTightMatching (labels (shift y δ t.S t.T)) M := by
  rw [shifted P]
  exact P.model.adjust_preserves_tight_of_matching h t.hS_subset t.hT_subset (tree_lockstep t)

theorem update_valid (h : Valid t es) (δ : ℤ) (l r : V) (hl : l ∈ t.S) (hr : r ∈ P.G.R)
    (hout : r ∉ t.T) (ht : P.model.Tight (labels (shift y δ t.S t.T)) l r)
    (hm : r ∈ M.matchedRight) :
    Valid (grow (changeTree t δ) l r hl hr hout ht hm)
      (update P (shift y δ t.S t.T) δ (partner (P := P) M hm) r es) := by
  have hs := shifted P y δ t.S t.T
  have ht' := ht
  rw [hs] at ht'
  have hz := h.grow δ hl hr hout ht' hm
  unfold Valid
  rw [update_eq]
  refine ⟨?_,?_,?_⟩
  · rw [hs]
    exact hz.nodup
  · dsimp only [grow,growWith,changeTree]
    rw [hs]
    exact hz.covers
  · dsimp only [grow,growWith,changeTree]
    rw [hs]
    exact hz.best

end CLRS.Experiments.Assignment
