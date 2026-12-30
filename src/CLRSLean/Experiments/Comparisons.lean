import CLRSLean.FourthEdition.Chapter_05.Section_05_3_Randomized_Algorithms.FisherYates.Uniformity
import CLRSLean.FourthEdition.Chapter_06.Section_06_4_Heapsort.CostedExecution
import CLRSLean.FourthEdition.Chapter_09.Section_09_3_Selection_In_Worst_Case_Linear_Time.MeasuredSelect

/-! # Heap repair, permutation sampling and comparison of selection algorithms -/

namespace CLRS.Experiments
open Chapter05 Chapter06 Chapter09

/-- Count each placement of the choice vector once, including the final forced choice. -/
def shuffle : (n : Nat) → ChoiceVector n → Equiv.Perm (Fin n) × Nat
  | 0, _ => (1, 0)
  | n + 1, c =>
    let (i, rest) := choiceVectorSuccEquiv n c
    let (suffix, steps) := shuffle n rest
    (fisherYatesStep i suffix, steps + 1)

theorem shuffle_correct (n : Nat) (c : ChoiceVector n) :
    (shuffle n c).1 = fisherYates c := by
  induction n with
  | zero => simp [shuffle]
  | succ n ih =>
    simp only [shuffle, ih]
    rfl

theorem shuffle_cost (n : Nat) (c : ChoiceVector n) : (shuffle n c).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [shuffle, ih]

open Probability in
theorem shuffle_uniform (n : Nat) (sigma : Equiv.Perm (Fin n)) :
    fintypeExpect (fun c : ChoiceVector n => indicator ((shuffle n c).1 = sigma)) =
      1 / (Fintype.card (Equiv.Perm (Fin n)) : Real) := by
  simp only [shuffle_correct]
  exact fisherYates_uniform n sigma

/-- Reject malformed active segments before accessing the heap. -/
def heapRepair (a : List Nat) (n i : Nat) : Option (List Nat × Nat) :=
  if n ≤ a.length ∧ i < n then some (maxHeapifyFuelWithCost n a n i) else none

theorem heapRepair_correct {a : List Nat} {n i start : Nat} {out : List Nat × Nat}
    (ok : heapRepair a n i = some out)
    (exc : ArrayMaxHeapExceptFrom a n start i) (hs : start ≤ i)
    (parent : BadChildrenLeParent a n start i) :
    out.1.Perm a ∧ ArrayMaxHeapFrom out.1 n start ∧
    ∀ j, n ≤ j → valAt out.1 j = valAt a j := by
  unfold heapRepair at ok
  split at ok
  · rename_i h
    cases ok
    rw [maxHeapifyFuelWithCost_result]
    exact ⟨maxHeapifyFuel_perm _ _ _ _,
      arrayMaxHeapFrom_of_maxHeapifyFuel exc hs h.2 parent (Nat.sub_le _ _),
      fun _ hj => maxHeapifyFuel_valAt_of_heapSize_le h.1 h.2 hj⟩
  · contradiction

theorem heapRepair_cost {a : List Nat} {n i : Nat} {out : List Nat × Nat}
    (ok : heapRepair a n i = some out) : out.2 ≤ Nat.log 2 n + 1 := by
  unfold heapRepair at ok
  split at ok
  · rename_i h
    cases ok
    exact maxHeapifyFuelWithCost_cost_le_log _ _ _ _ h.2
  · contradiction

/-- Two rank certificates cannot describe different values, even in a tied block. -/
theorem rank_unique {xs : List Nat} {k x y : Nat}
    (hx : RankCertificate xs k x) (hy : RankCertificate xs k y) : x = y := by
  have sep (a b : Nat) (h : a < b) : leCount a xs ≤ ltCount b xs := by
    cases b with
    | zero => omega
    | succ b =>
      simpa [leCount, ltCount, Nat.lt_succ_iff] using
        leCount_mono_of_le (Nat.le_of_lt_succ h) xs
  rcases lt_trichotomy x y with h | h | h
  · exact ((not_lt_of_ge hy.2.1) (hx.2.2.trans_le (sep _ _ h))).elim
  · exact h
  · exact ((not_lt_of_ge hx.2.1) (hy.2.2.trans_le (sep _ _ h))).elim

theorem selection_agrees (s : Probability.Schedule) {k : Nat} {xs : List Nat}
    (hk : k < xs.length) :
    (MeasuredSelect.select k xs).value = (PositionSelect.select s k xs).value := by
  obtain ⟨x, hx, rx, _⟩ := MeasuredSelect.select_correct hk
  obtain ⟨y, _, hy, ry⟩ := PositionSelect.select_success s hk
  rw [hx, hy, rank_unique rx ry]

end CLRS.Experiments
