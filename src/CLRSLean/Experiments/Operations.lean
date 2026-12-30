import CLRSLean.FourthEdition.Chapter_10.Section_10_1_Simple_Array_Based_Data_Structures
import CLRSLean.FourthEdition.Chapter_12.Section_12_1_Binary_Search_Trees

/-!
# Work on the queue and tree operations actually executed

The queue uses the chapter step, including its rejection path. A unit is
one store read, one store write or one evaluation of the wrapping index.
Tree operations count key comparisons, descent into the successor subtree,
and rebuilding the context. Persistent allocation is outside both models.
-/

namespace CLRS.Experiments.Ring
open Chapter10 ArrayQueue

structure Work where
  reads : Nat
  writes : Nat
  wraps : Nat
  deriving DecidableEq

def Work.total (w : Work) := w.reads + w.writes + w.wraps

variable {α : Type}

/-- A successful put checks the prospective tail then computes the new tail.
A full put computes it once. A get only advances the head on success. -/
def charge (a : Request α) (r : Reply α) (w : Work) : Work :=
  match a, r with
  | .put _, .accepted => ⟨w.reads, w.writes + 1, w.wraps + 2⟩
  | .put _, _ => ⟨w.reads, w.writes, w.wraps + 1⟩
  | .get, .value _ => ⟨w.reads + 1, w.writes, w.wraps + 1⟩
  | .get, _ => w

def run (q : ArrayQueue α) : List (Request α) → (List (Reply α) × ArrayQueue α) × Work
  | [] => (([], q), ⟨0, 0, 0⟩)
  | a :: ops =>
    let (r, next) := step q a
    let ((rs, last), w) := run next ops
    ((r :: rs, last), charge a r w)

theorem erase (q : ArrayQueue α) (ops : List (Request α)) :
    (run q ops).1 = trace step q ops := by
  induction ops generalizing q with
  | nil => rfl
  | cons a ops ih =>
    simp only [run, trace]
    exact congrArg (fun z => ((step q a).1 :: z.1, z.2)) (ih (step q a).2)

theorem correct {q : ArrayQueue α} (h : q.Valid) (ops : List (Request α)) :
    let out := (run q ops).1
    out.2.Valid ∧ out.2.capacity = q.capacity ∧
    (out.1, out.2.contents) = trace (listStep q.capacity) q.contents ops := by
  rw [erase]
  exact trace_correct h ops

theorem cost {q : ArrayQueue α} (h : q.Valid) (ops : List (Request α)) :
    (run q ops).2.total ≤ 3 * ops.length := by
  induction ops generalizing q with
  | nil => simp [run, Work.total]
  | cons a ops ih =>
    have prev := ih (step_correct h a).1
    have bound (r : Reply α) (w : Work) : (charge a r w).total ≤ w.total + 3 := by
      cases a <;> cases r <;> simp [charge, Work.total] <;> omega
    simp only [run, List.length_cons]
    exact (bound _ _).trans (by omega)

end CLRS.Experiments.Ring

namespace CLRS.Experiments.Tree
open Chapter12 BSTree

def lookup (x : Nat) : BSTree → Bool × Nat
  | .empty => (false, 0)
  | .node l k r =>
    if x = k then (true, 1) else
      let child := if x < k then lookup x l else lookup x r
      (child.1, child.2 + 2)

theorem lookup_erase (x : Nat) (t : BSTree) : (lookup x t).1 = search x t := by
  induction t with
  | empty => rfl
  | node l k r il ir =>
    simp only [lookup, search]
    split_ifs <;> simp_all

theorem lookup_correct (x : Nat) {t : BSTree} (h : t.Ordered) :
    (lookup x t).1 = true ↔ InTree x t := by
  rw [lookup_erase, search_eq_true_iff h]

theorem lookup_cost (x : Nat) (t : BSTree) : (lookup x t).2 ≤ 2 * height t := by
  induction t with
  | empty => simp [lookup, height]
  | node l k r il ir =>
    simp only [lookup, height]
    split_ifs <;> simp only <;> omega

/-- Follow the chapter zipper path. Charge each key test, frame rebuilt,
splice and both successor traversals (read minimum and remove minimum). -/
def removeAt (x : Nat) : BSTree → List Frame → BSTree × Nat
  | .empty, ctx => ((Zipper.mk .empty ctx).toTree, ctx.length)
  | .node l k r, ctx =>
    if x < k then
      let z := removeAt x l (.fromLeft k r :: ctx)
      (z.1, z.2 + 1)
    else if k < x then
      let z := removeAt x r (.fromRight k l :: ctx)
      (z.1, z.2 + 2)
    else
      (transplant ⟨node l k r, ctx⟩ (deleteRoot (node l k r)),
       ctx.length + 2 + deleteRootCost (node l k r))

theorem removeAt_erase (x : Nat) (t : BSTree) (ctx : List Frame) :
    (removeAt x t ctx).1 = deleteViaTransplant x t ctx := by
  induction t generalizing ctx with
  | empty => rfl
  | node l k r il ir =>
    simp only [removeAt, deleteViaTransplant]
    split_ifs
    · exact il _
    · exact ir _
    · cases r <;> rfl

theorem removeAt_cost (x : Nat) (t : BSTree) (ctx : List Frame) :
    (removeAt x t ctx).2 ≤ ctx.length + 3 * height t + 5 := by
  induction t generalizing ctx with
  | empty => simp [removeAt, height]
  | node l k r il ir =>
    have h := deleteRootCost_le (.node l k r)
    specialize il (.fromLeft k r :: ctx)
    specialize ir (.fromRight k l :: ctx)
    simp only [removeAt, height, List.length_cons] at *
    split_ifs <;> simp only <;> omega

def erase (x : Nat) (t : BSTree) := removeAt x t []

theorem erase_correct (x : Nat) {t : BSTree} (h : t.Ordered) :
    (erase x t).1 = delete x t ∧ (erase x t).1.Ordered ∧
    ∀ y, search y (erase x t).1 = true ↔ search y t = true ∧ y ≠ x := by
  rw [erase, removeAt_erase, deleteViaTransplant_eq_delete]
  exact ⟨rfl, delete_ordered h, fun _ => search_delete_eq_true_iff h⟩

theorem erase_cost (x : Nat) (t : BSTree) : (erase x t).2 ≤ 3 * height t + 5 := by
  simpa [erase] using removeAt_cost x t []

end CLRS.Experiments.Tree
