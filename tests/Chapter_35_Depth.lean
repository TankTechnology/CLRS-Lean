import CLRSLean.FourthEdition.Chapter_35

open CLRS.SetCover CLRS.ApproxSubsetSum
private def tied : Finset (Finset ℕ) := {{0}, {1}, {2}, {3}}
private def ground : Finset ℕ := {0, 1, 2, 3}

private theorem cover : Covers ground tied := by
  intro x hx
  refine ⟨{x}, ?_, by simp⟩
  simpa [tied, ground] using hx

example (C : Finset (Finset ℕ)) (hC : C ⊆ tied) (hc : Covers ground C) :
    ((greedySetCover tied ground cover).card : ℚ) ≤ C.card := by
  have h := CLRS.SetCover.greedySetCover_card_approx ground tied cover 1
    (by simp [tied]) C hC hc
  simpa [harmonic] using h

example : (greedySetCover tied ∅ (by simp)).card = 0 := by
  rw [greedySetCover.eq_1]
  simp

example : ¬ ∀ S ∈ insert ({0,1} : Finset ℕ) tied, S.card ≤ 1 := by
  intro h
  have := h {0,1} (by simp)
  simp at this

-- Preserve the entire list and the zero seed even with duplicates and an oversized item.
example (δ : ℝ) :
    (approxListsWithCost δ 4 [2,0,2,7]).value = approxLists δ 4 [2,0,2,7] ∧
    0 ∈ (approxListsWithCost δ 4 [2,0,2,7]).value ∧
    7 ∉ (approxListsWithCost δ 4 [2,0,2,7]).value := by
  rw [CLRS.ApproxSubsetSum.approxListsWithCost_value]
  exact ⟨rfl, zero_mem_approxLists _ _ _, fun h => (by decide : ¬ 7 ≤ 4)
    (mem_approxLists_le_t _ _ _ _ h)⟩

example (δ : ℝ) : (approxListsWithCost δ 0 []).value = [0] := by
  rw [approxListsWithCost_value, approxLists]
