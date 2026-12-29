import CLRSLean.FourthEdition.Chapter_32

open CLRS.Chapter32

-- Resume a scan, mismatch on the next symbol and finish with a full match.
example : deltaStar [1,2,1] 2 [2,1,2,1] = 3 := by
  rw [CLRS.Chapter32.deltaStar_eq_suffixLen _ _ _ (by decide)]
  native_decide

example : ¬ 4 ≤ [1,2,1].length := by decide

example : (computePrefixFunction [1,2,1,2,1]).getD 4 0 = 3 ∧
    (computePrefixFunction [1,2,1,2,1]).getD 0 0 = 0 := by
  constructor <;> rw [CLRS.Chapter32.computePrefixFunction_correct _ _ (by decide)] <;> native_decide

example : computePrefixFunction ([] : List ℕ) = [] := rfl

-- The probes charge up to the pattern length plus one, even on a miss.
example : suffixArrayQueryWork [1,1,1,1] [1,1,1] ≤ 32 ∧
    suffixArrayQueryWork ([] : List ℕ) [1,2] ≤ 12 ∧
    suffixArrayQueryWork [1,1] [1,1,1,1] ≤ 30 := by
  exact ⟨CLRS.Chapter32.suffixArrayQueryWork_le _ _, suffixArrayQueryWork_le _ _,
    suffixArrayQueryWork_le _ _⟩
