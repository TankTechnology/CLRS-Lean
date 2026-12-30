import CLRSLean.Experiments.Flow.EdmondsKarp
import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.SparseExecution.Timeline

/-!
# Capacity-independent bound for the integral implementation

The chapter's critical-edge analysis applies to the actual sequence of
shortest paths found by the integer solver. The final unsuccessful search
adds at most one more cube of residual tests.
-/

noncomputable section

namespace CLRS.Experiments.EK

open CLRS.Chapter26 SparseEK Finset

variable {V : Type} [Fintype V] [LinearOrder V] {g : Network V} {a : State g}

private theorem f_ext {x y : CLRS.Chapter26.Flow V g.model} (he : x.f = y.f) : x = y := by
  cases x
  cases y
  cases he
  rfl

private def step (a : State g) : State g :=
  match (search a).out with
  | .found p => p.next
  | .done _ _ => a

private def selectPath (a : State g) : Option (ShortestAugmentingPath a.flow) :=
  match (search a).out with
  | .found p => some p.shortest
  | .done _ _ => none

private theorem step_eq (a : State g) : (step a).flow =
    match selectPath a with
    | none => a.flow
    | some p => a.flow.augment p.path := by
  unfold step selectPath
  cases (search a).out with
  | done => rfl
  | found p =>
    change p.next.flow = a.flow.augment p.shortest.path
    have eq : p.next.flow.f = (a.flow.augment p.shortest.path).f := funext fun u =>
      funext (p.push_eq u)
    exact f_ext eq

private def atStep (a : State g) : ℕ → State g
  | 0 => a
  | i+1 => step (atStep a i)

private theorem shift (a : State g) (i : ℕ) :
    atStep a (i+1) = atStep (step a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg step ih

private def timeline (a : State g) : Timeline g.model where
  flow i := (atStep a i).flow
  path i := selectPath (atStep a i)
  next i := by
    rw [atStep,step_eq]
    cases selectPath (atStep a i) <;> rfl

private theorem follows (k : ℕ) (a : State g) (h : (budget g : ℤ) ≤ value g a.f + k) :
    let r := loop k a h
    (∀ i < r.events.length, (timeline a).Augments i) ∧
    r.probes ≤ (r.events.length + 1) * (Fintype.card V * Fintype.card V ^ 2) := by
  induction k generalizing a with
  | zero =>
    have he := (loop 0 a h).count
    exact ⟨fun i hi => by omega, (loop 0 a h).bound.trans
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _)))⟩
  | succ k ih =>
    rw [loop]
    cases e : (search a).out with
    | done cut hc =>
      exact ⟨fun i hi => False.elim (Nat.not_lt_zero i hi),by simpa using (search a).bound⟩
    | found p =>
      have hp : (budget g : ℤ) ≤ value g p.next.f + k := by
        obtain ⟨eq,hp⟩ := p.increase
        omega
      obtain ⟨ht,hw⟩ := ih _ hp
      constructor
      · intro i hi
        cases i with
        | zero =>
          change ∃ q, selectPath a = some q
          exact ⟨p.shortest,by simp [selectPath,e]⟩
        | succ i =>
          change ∃ q, selectPath (atStep a (i+1)) = some q
          rw [shift,show step a = p.next by simp [step,e]]
          exact ht i (Nat.lt_of_succ_lt_succ hi)
      · dsimp only [List.length_cons]
        rw [Nat.succ_mul]
        exact Nat.add_le_add hw (search a).bound

theorem edmondsKarp_sparse_work (g : Network V) :
    let r := edmondsKarp g
    let n := Fintype.card V
    let m := (positiveArcs g.model).card
    r.events.length ≤ 2 * m * n ∧ r.probes ≤ (2 * m * n + 1) * n^3 := by
  obtain ⟨ht,hw⟩ := follows (budget g) (empty g) (by simp [value,empty])
  have hc := ((timeline (empty g)).all_steps_bound _ ht).trans
    (Nat.mul_le_mul_right _ (support_card_le g.model))
  refine ⟨hc,hw.trans ?_⟩
  rw [show Fintype.card V ^ 3 = Fintype.card V * Fintype.card V ^ 2 by ring]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hc)

end CLRS.Experiments.EK
