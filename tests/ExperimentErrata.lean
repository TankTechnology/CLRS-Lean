import CLRSLean.FourthEdition.Chapter_25
import CLRSLean.FourthEdition.Chapter_30
import CLRSLean.FourthEdition.Chapter_33
import CLRSLean.FourthEdition.Chapter_35
import CLRSLean.Experiments.OfflineLRU
import CLRSLean.Audit.Axioms

/-! Independent boundary checks for the fourth-edition errata review. -/

namespace FamilyReview.Errata

open CLRS.Matchings CLRS.Chapter26 in
-- Page 705. An alternating path with a matched endpoint cannot witness augmentation.
example {V : Type} [Fintype V] [DecidableEq V] {G : BipartiteGraph V}
    {M : Matching V G} {p : List V} (hne : p ≠ []) (l r : V)
    (h : (p.head hne, r) ∈ M.edges ∨ (l, p.getLast hne) ∈ M.edges) :
    ¬IsAugmentingPath G M p := by
  intro hp
  exact h.elim (hp.head_unmatched hne r) (hp.getLast_unmatched hne l)

-- Page 805. At one slot the two policies incur exactly the same number of misses.
#assert_axioms CLRS.Experiments.OfflineLRU.miss_bounds

open CLRS.OnlineCaching CLRS.Caching.Belady.IndexedEviction in
example (xs : List Nat) : lruMissesGo 1 [] xs = (execute 1 xs).result.misses := by
  obtain ⟨h₁, h₂⟩ := CLRS.Experiments.OfflineLRU.miss_bounds (k := 1) (by decide) xs
  exact le_antisymm (by simpa using h₂) h₁

open CLRS.OnlineCaching CLRS.Caching.Belady.IndexedEviction in
-- A short cycle separates the two policies across phase boundaries.
example : let xs := [1, 2, 3, 1, 2, 3]
    lruMissesGo 2 [] xs = 6 ∧ (execute 2 xs).result.misses = 4 := by native_decide

open CLRS.OnlineCaching in
-- Empty-start is essential. One resident page can make a nonempty phase free.
example : Schedule 1 {7} [7] {7} 0 ∧ (phases 1 [7]).length = 1 := by
  constructor
  · exact .cons {7} {7} 7 [] {7} 0 (by simp) (by simp) (by simp)
      (by simp) (.nil _ (by simp))
  · rw [phases_cons_eq 1 [7] (by simp)]
    have h : (firstPhase 1 [7]).2 = [] := by simp [firstPhase, phaseGo]
    rw [h]
    simp [phases, WellFounded.fix_eq]

open CLRS.Chapter30 in
-- Page 892. Exercise the explicit inverse at the positive-length boundary.
example (a : CoeffVector ℚ 1) : idft 1 (dft 1 a) = a :=
  idft_dft (by decide) (by simp) a

open CLRS.GradientDescent in
-- Page 1031. Evaluation at a zero step stays at the starting point.
example (f : ℝ → ℝ) (x : ℝ) : f (gradientStep 0 x f) = f x := by
  simp [gradientStep]

open CLRS.SetCover in
-- Pages 1118 and 1119. The one-set instance costs one even though the log term vanishes.
example : let X : Finset Nat := {0}
    let F : Finset (Finset Nat) := {X}
    ∀ h : Covers X F, greedyCost F X h = 1 ∧ (⌈Real.log (X.card : ℝ)⌉ : ℤ) = 0 := by
  intro X F h
  have pick (hf : F.Nonempty) : pickSet F X hf = X :=
    Finset.mem_singleton.mp (pickSet_mem F X hf)
  have hn : X ≠ ∅ := by simp [X]
  constructor
  · rw [greedyCost, dif_neg hn]
    simp only [pick, Finset.sdiff_self]
    rw [greedyCost]
    simp
  · simp [X]

end FamilyReview.Errata
