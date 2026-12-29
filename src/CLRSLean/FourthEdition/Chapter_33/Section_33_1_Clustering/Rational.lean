import CLRSLean.FourthEdition.Chapter_33.Section_33_1_Clustering

/-!
# A deterministic rational Lloyd iteration

For one-dimensional data each comparison and average is computed in the
rationals. The least index breaks ties and an empty cluster gets center zero.
The real objective decreases weakly for any finite iteration count.
-/

namespace CLRS.KMeans.Rational
open Finset
variable {n k : ℕ}

def minimizers (c : Fin k → ℚ) (p : ℚ) : Finset (Fin k) :=
  univ.filter fun i => ∀ j, (p - c i)^2 ≤ (p - c j)^2

private theorem exists_minimizer (c : Fin k → ℚ) (p : ℚ) (hk : 0 < k) :
    (minimizers c p).Nonempty := by
  obtain ⟨i, hi, h⟩ := univ.exists_min_image (fun j => (p - c j)^2)
    ⟨⟨0, hk⟩, mem_univ _⟩
  exact ⟨i, mem_filter.mpr ⟨hi, fun j => h j (mem_univ j)⟩⟩

def nearest (c : Fin k → ℚ) (p : ℚ) (hk : 0 < k) : Fin k :=
  (minimizers c p).min' (exists_minimizer c p hk)

theorem nearest_first (c : Fin k → ℚ) (p : ℚ) (hk : 0 < k) (i : Fin k)
    (h : ∀ j, (p - c i)^2 ≤ (p - c j)^2) : nearest c p hk ≤ i :=
  min'_le _ _ (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem nearest_le (c : Fin k → ℚ) (p : ℚ) (hk : 0 < k) (i : Fin k) :
    ‖(p : ℝ) - c (nearest c p hk)‖^2 ≤ ‖(p : ℝ) - c i‖^2 := by
  have h := (mem_filter.mp (min'_mem _ (exists_minimizer c p hk))).2 i
  simp only [Real.norm_eq_abs, sq_abs]
  unfold nearest
  exact_mod_cast h

def assign (p : Fin n → ℚ) (C : Clustering n k ℚ) (hk : 0 < k) : Clustering n k ℚ :=
  ⟨fun i => nearest C.centroid (p i) hk, C.centroid⟩

def update (p : Fin n → ℚ) (C : Clustering n k ℚ) : Clustering n k ℚ :=
  ⟨C.assign, fun j => (∑ i ∈ cluster C j, p i) / (cluster C j).card⟩

def run (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) : ℕ → Clustering n k ℚ
  | 0 => C
  | m + 1 => update p (assign p (run p hk C m) hk)

def embed (C : Clustering n k ℚ) : Clustering n k ℝ :=
  ⟨C.assign, fun j => (C.centroid j : ℝ)⟩

theorem update_embed (p : Fin n → ℚ) (C : Clustering n k ℚ) :
    embed (update p C) = updateStep (fun i => (p i : ℝ)) (embed C) := by
  unfold embed updateStep
  congr 1
  funext j
  simp [update, clusterMean, mean, cluster, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem run_succ_le (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : ℕ) :
    kMeansCost (fun i => (p i : ℝ)) (embed (run p hk C (m + 1))) ≤
      kMeansCost (fun i => (p i : ℝ)) (embed (run p hk C m)) := by
  rw [run, update_embed]
  refine (updateStep_cost_le _ _).trans ?_
  apply sum_le_sum
  intro i _
  exact nearest_le (run p hk C m).centroid (p i) hk ((run p hk C m).assign i)

theorem run_cost_le (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : ℕ) :
    kMeansCost (fun i => (p i : ℝ)) (embed (run p hk C m)) ≤
      kMeansCost (fun i => (p i : ℝ)) (embed C) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact (run_succ_le p hk C m).trans ih

end CLRS.KMeans.Rational
