import CLRSLean.FourthEdition.Chapter_08

open CLRS.Chapter08

-- An assignment-dependent rank can reverse the bucket order. The work bound
-- still holds, independent of any claim about global sortedness.
example :
    CLRS.Probability.fintypeExpect (fun a : Fin 2 → Fin 2 =>
      ((bucketSortByRankWithCost 2 (fun i => (a i : Nat)) (fun i => 1 - (a i : Nat))
        (List.finRange 2)).2 : ℝ)) ≤ 24 := by
  simpa only [Nat.cast_ofNat, show (12 : ℝ) * 2 = 24 by norm_num] using expectedBucketExecutionWork_le 2 (by decide) (fun a i => 1 - (a i : Nat))
