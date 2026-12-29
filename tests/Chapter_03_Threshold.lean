import CLRSLean.FourthEdition.Chapter_03

open Filter CLRS.Chapter03

-- Negative initial values are harmless once both sides vanish permanently.
example : isBigTheta (fun n : ℕ => if n = 0 then (-1 : ℝ) else 0) (fun _ => 0) := by
  have h : ∀ᶠ n : ℕ in atTop, 0 ≤ (if n = 0 then (-1 : ℝ) else 0) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [show n ≠ 0 by omega]
  apply (isBigTheta_iff_clrs h (Eventually.of_forall fun _ => le_rfl)).mpr
  refine ⟨1, 1, one_pos, one_pos, 1, ?_⟩
  intro n hn
  simp [show n ≠ 0 by omega]

-- A strict bound would be impossible if the comparison function vanished forever.
example : ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (0 : ℝ) < 1 * 0 := by
  rintro ⟨n, h⟩
  simpa using h n le_rfl

example {f g : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 < g n)
    (ho : isLittleO f g) : ∃ N, ∀ n ≥ N, 0 ≤ f n ∧ f n < 2 * g n :=
  (isLittleO_iff_clrs_strict hf hg).mp ho 2 (by norm_num)

example : (⌊(-1 / 2 : ℝ)⌋ : ℝ) ≤ -1/2 ∧ -1/2 < (⌊(-1 / 2 : ℝ)⌋ : ℝ) + 1 :=
  clrs_floor_bounds _
