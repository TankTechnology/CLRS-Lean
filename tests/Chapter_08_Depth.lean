import CLRSLean.FourthEdition.Chapter_08

open CLRS.Chapter08 CLRS.Probability

-- The two-digit result is intentionally truncated.
private def decimal (d : Nat) :=
  Nat.ofDigits 10 ((baseDigitsLow 10 d id).map (fun digit => digit 123))

example : decimal 2 = 23 ∧ decimal 3 = 123 ∧ decimal 0 = 0 := by
  simp only [decimal, CLRS.Chapter08.baseDigitsLow_value_eq_mod_pow]
  decide

private def tagged : List (Nat × Nat) := [(21,0),(12,1),(21,2),(11,3)]

example : let digits := baseDigitsLow 10 2 (Prod.fst : Nat × Nat → Nat)
          (radixSortByWithIndexedWork 9 digits tagged).2 = 88 ∧
            (radixSortByWithCost 9 digits tagged).2 = 56 ∧
            (radixSortByWithIndexedWork 9 digits tagged).1 = [(11,3),(12,1),(21,0),(21,2)] := by
  have h := baseDigitsLow_allDigitsLe 10 2 Prod.fst tagged (by decide)
  exact ⟨CLRS.Chapter08.radixSortByWithIndexedWork_cost_eq 9 _ _ h,
    radixSortByWithCost_cost_eq 9 _ _ h, by native_decide⟩

example : radixSortByWithIndexedWork 9 [] tagged = (tagged,0) := by native_decide

private def byTen (n : Nat) := n / 10
private def items := [21,11,12,0,11]

example : let ys := bucketSortByRank 3 byTen id items
          OrderedBy id ys ∧ ys.Perm items ∧ ys = [0,11,11,12,21] := by
  have ho := CLRS.Chapter08.bucketSortByRank_correct 3 byTen id items
    (by simp [AllKeysLt,byTen,items]) (by intro x y h; simp [byTen] at *; omega)
  exact ⟨ho.1,ho.2.2,by native_decide⟩

-- Reversing the ranks violates the cross-bucket hypothesis at 0 and 1.
example : ¬ (∀ x y : Nat, id x < id y → 1 - x ≤ 1 - y) :=
  fun h => (by decide : ¬ (1 : Nat) - 0 ≤ 1 - 1) (h 0 1 (by decide))

example : fintypeExpect (fun a : Fin 3 → Fin 2 => bucketSecondMoment a) = 6 ∧
    fintypeExpect (fun a : Fin 3 → Fin 3 => bucketSecondMoment a) = 5 ∧
    fintypeExpect (fun a : Fin 0 → Fin 2 => bucketSecondMoment a) = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    rw [CLRS.Chapter08.expectedBucketQuadraticCost_eq_secondMoment (by decide)] <;>
    norm_num [expectedBucketQuadraticCost]
