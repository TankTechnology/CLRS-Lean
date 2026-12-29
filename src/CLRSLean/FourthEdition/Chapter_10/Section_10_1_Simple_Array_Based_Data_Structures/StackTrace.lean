import CLRSLean.FourthEdition.Chapter_10.Section_10_1_Simple_Array_Based_Data_Structures

/-!
# Array stack histories

Use the same request, reply and trace language as for circular queues.
The logical stack starts at the highest occupied slot. A pop lowers the
pointer without clearing any cells. Two stores agreeing on the live prefix
produce identical replies and logical contents for any continuation.
-/

namespace CLRS.Chapter10.ArrayStack

open CLRS.Chapter10.ArrayQueue (Request Reply trace)

variable {α : Type*} {s : ArrayStack α}

/-- Top first, ignoring all slots above the live prefix. -/
def contents (s : ArrayStack α) : List α := ((List.range s.top).map s.store).reverse

@[simp] theorem contents_length (s : ArrayStack α) : s.contents.length = s.top := by
  simp [contents]

private theorem push_contents (s : ArrayStack α) (x : α) :
    (ArrayStack.mk (arrayWrite s.top x s.store) (s.top + 1) s.capacity).contents =
      x :: s.contents := by
  have h : (List.range s.top).map (arrayWrite s.top x s.store) =
      (List.range s.top).map s.store :=
    List.map_congr_left fun i hi => Function.update_of_ne (List.mem_range.mp hi).ne _ _
  simp only [contents, List.range_succ, List.map_append, h]
  simp [arrayWrite]

private theorem pop_contents (h : s.top ≠ 0) :
    s.contents = arrayRead s.store (s.top - 1) ::
      (ArrayStack.mk s.store (s.top - 1) s.capacity).contents := by
  have he : List.range s.top = List.range (s.top - 1) ++ [s.top - 1] := by
    rw [← List.range_succ, show (s.top - 1).succ = s.top by omega]
  simp [contents, he, arrayRead]

/-- A failed operation produces a rejection and leaves the state unchanged. -/
def step (s : ArrayStack α) : Request α → Reply α × ArrayStack α
  | .put x => match arrayPush x s with
    | none => (.rejected, s)
    | some t => (.accepted, t)
  | .get => match arrayPop s with
    | none => (.rejected, s)
    | some (x,t) => (.value x, t)

/-- Bounded LIFO specification, with the entire capacity available. -/
def listStep (capacity : Nat) (xs : List α) : Request α → Reply α × List α
  | .put x => if xs.length < capacity then (.accepted, x :: xs) else (.rejected, xs)
  | .get => match xs with
    | [] => (.rejected, [])
    | x :: ys => (.value x, ys)

theorem step_correct (h : s.Valid) (a : Request α) :
    (s.step a).2.Valid ∧ (s.step a).2.capacity = s.capacity ∧
      ((s.step a).1, (s.step a).2.contents) = listStep s.capacity s.contents a := by
  cases a with
  | put x =>
    by_cases hroom : s.top < s.capacity
    · simp only [step, arrayPush, listStep, contents_length, if_pos hroom, push_contents]
      exact ⟨hroom, trivial, trivial⟩
    · simp [step, arrayPush, listStep, hroom, h]
  | get =>
    by_cases he : s.top = 0
    · have hempty : s.contents = [] := by simp [contents, he]
      simp [step, arrayPop, he, h, hempty, listStep]
    · simp only [step, arrayPop, if_neg he, pop_contents he, listStep]
      exact ⟨Nat.le_trans (Nat.sub_le _ _) h, trivial, trivial⟩

/-- Every finite history, hence every prefix, refines a list stack and preserves
the capacity and valid pointer bounds. -/
theorem trace_correct (h : s.Valid) (ops : List (Request α)) :
    let out := trace step s ops
    out.2.Valid ∧ out.2.capacity = s.capacity ∧
      (out.1, out.2.contents) = trace (listStep s.capacity) s.contents ops := by
  induction ops generalizing s with
  | nil => exact ⟨h,rfl,rfl⟩
  | cons op ops ih =>
    obtain ⟨hv,hc,hs⟩ := step_correct h op
    obtain ⟨hv',hc',hs'⟩ := ih hv
    refine ⟨hv',hc'.trans hc,?_⟩
    rw [hc] at hs'
    simp only [trace, ← hs, ← hs']

/-- A difference in a stale cell is invisible even if later pushes reuse it. -/
theorem trace_congr {t : ArrayStack α} (hs : s.Valid) (ht : t.Valid)
    (hc : s.capacity = t.capacity) (hp : s.top = t.top)
    (hlive : ∀ i < s.top, s.store i = t.store i) (ops : List (Request α)) :
    let a := trace step s ops
    let b := trace step t ops
    (a.1, a.2.contents) = (b.1, b.2.contents) := by
  have he : s.contents = t.contents := by
    unfold contents
    rw [← hp]
    exact congrArg List.reverse (List.map_congr_left fun i hi => hlive i (List.mem_range.mp hi))
  exact (trace_correct hs ops).2.2.trans
    (by rw [he, hc]; exact (trace_correct ht ops).2.2.symm)

end CLRS.Chapter10.ArrayStack
