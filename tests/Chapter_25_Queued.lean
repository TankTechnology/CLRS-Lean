import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_25.Section_25_2_Stable_Marriage.Queued

open CLRS.StableMarriage CLRS.StableMarriage.Queued CLRS.Matchings

#assert_axioms CLRS.StableMarriage.Queued.Lists.executeQueue_stable
#assert_axioms CLRS.StableMarriage.Queued.Lists.executeQueue_optimal
#assert_axioms CLRS.StableMarriage.Queued.Lists.executeQueue_work
#assert_axioms CLRS.StableMarriage.Queued.Lists.executeQueue_valid

-- Both proposers want receiver 0, who prefers proposer 1. Proposer 0
-- returns to the queue and succeeds at the next cursor position.
private def displaced : Lists 2 2 where
  order _ := Equiv.refl _
  ranks _ := Equiv.swap 0 1

example : displaced.result.mPartner 0 = some 1 ∧ displaced.result.mPartner 1 = some 0 ∧
    displaced.executeQueue.proposals = 3 ∧ displaced.executeQueue.pushes = 3 ∧
    displaced.executeQueue.cursorReads = 4 ∧ displaced.preprocessing = 8 := by native_decide

example : Pairing.Stable displaced.profile displaced.result ∧
    ¬validPartner displaced.profile 0 0 := by
  refine ⟨displaced.executeQueue_stable, ?_⟩
  intro h
  obtain ⟨k,hk,hr⟩ := displaced.executeQueue_optimal 0 0 h
  rw [show displaced.result.mPartner 0 = some 1 by native_decide] at hk
  have he := Option.some.inj hk
  subst k
  exact (by decide : ¬ ((1 : Fin 2).val ≤ (0 : Fin 2).val)) hr

private def exhausted : Lists 2 1 where
  order _ := Equiv.refl _
  ranks _ := Equiv.swap 0 1

example : exhausted.result.mPartner 0 = none ∧ exhausted.result.mPartner 1 = some 0 ∧
    exhausted.executeQueue.queue = [] ∧ exhausted.executeQueue.proposals = 2 ∧
    exhausted.executeQueue.pushes = 2 := by native_decide

example : ¬ validPartner exhausted.profile 0 0 := by
  intro h
  obtain ⟨k,hk,_⟩ := exhausted.executeQueue_optimal _ _ h
  rw [show exhausted.result.mPartner 0 = none by native_decide] at hk
  contradiction

example (m : ℕ) (p : Lists m 0) : p.executeQueue.proposals = 0 ∧ p.executeQueue.queue = [] :=
  ⟨Nat.eq_zero_of_le_zero (by simpa using p.executeQueue_work.1), p.executeQueue_valid.2⟩

example (n : ℕ) (p : Lists 0 n) : p.executeQueue.proposals = 0 ∧ p.executeQueue.queue = [] :=
  ⟨Nat.eq_zero_of_le_zero (by simpa using p.executeQueue_work.1), p.executeQueue_valid.2⟩
