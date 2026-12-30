import CLRSLean.FourthEdition.Chapter_33.Section_33_1_Clustering.Rational
import CLRSLean.FourthEdition.Chapter_09.Section_09_2_Selection_In_Expected_Linear_Time.PositionExpectation

/-!
# Exact rational observations

A Lloyd snapshot measures the clustering objective. A selection branch
measures expected binary comparisons conditional on its first pivot. Both
are exact rational observations of chapter definitions. Evaluating all
branches is a small-input experiment with its own computational overhead.
-/

namespace CLRS.Experiments.Lloyd

open KMeans KMeans.Rational

variable {n k : ℕ}

/-- Sum of squared distances to assigned centers for one-dimensional data. -/
def objective (p : Fin n → ℚ) (C : Clustering n k ℚ) : ℚ :=
  ∑ i, (p i - C.centroid (C.assign i)) ^ 2

theorem objective_embed (p : Fin n → ℚ) (C : Clustering n k ℚ) :
    (objective p C : ℝ) = kMeansCost (fun i => (p i : ℝ)) (embed C) := by
  simp [objective, kMeansCost, embed, Real.norm_eq_abs, sq_abs]

/-- Include the starting state. Each subsequent snapshot uses its predecessor. -/
def snapshots (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) :
    ℕ → List (Clustering n k ℚ)
  | 0 => [C]
  | m + 1 => C :: snapshots p hk (update p (assign p C hk)) m

/-- Objectives in time order, starting at iteration zero. -/
def history (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : ℕ) : List ℚ :=
  (snapshots p hk C m).map (objective p)

private theorem run_shift (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : ℕ) :
    run p hk (update p (assign p C hk)) m = run p hk C (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [run, ih]
    rfl

/-- Streaming the states agrees with independently running each prefix. -/
theorem snapshots_eq (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : ℕ) :
    snapshots p hk C m = List.ofFn (fun i : Fin (m + 1) => run p hk C i.val) := by
  induction m generalizing C with
  | zero => simp [snapshots, run]
  | succ m ih =>
    rw [List.ofFn_succ, snapshots, ih]
    simp only [Fin.val_zero, Fin.val_succ, run_shift]
    rfl

theorem history_eq (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : ℕ) :
    history p hk C m = List.ofFn (fun i : Fin (m + 1) => objective p (run p hk C i.val)) := by
  rw [history, snapshots_eq, List.map_ofFn]
  rfl

/-- Every later displayed objective is bounded by every earlier one. -/
theorem history_nonincreasing (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : ℕ) :
    (history p hk C m).Pairwise (· ≥ ·) := by
  have anti : Antitone (fun i => objective p (run p hk C i)) := by
    apply antitone_nat_of_succ_le
    intro i
    apply (Rat.cast_le (K := ℝ)).mp
    rw [objective_embed, objective_embed]
    exact run_succ_le p hk C i
  rw [history_eq, List.pairwise_ofFn]
  exact fun _ _ hij => anti (Nat.le_of_lt hij)

end CLRS.Experiments.Lloyd

namespace CLRS.Experiments.Selection

open Chapter09.PositionSelect Probability

/-- One conditional mean for each first pivot, keeping repeated positions.
The empty input is a single terminal outcome with no draw. -/
def comparisonBranches (k : Nat) (xs : List Nat) : List ℚ :=
  match program xs.length k xs with
  | .done r => [r.comparisons]
  | .pick _ _ next => List.ofFn (fun i => (next i).mean fun r => r.comparisons)

/-- Arithmetic mean of the conditional means, weighted uniformly by position. -/
def meanComparisons (k : Nat) (xs : List Nat) : ℚ :=
  let branches := comparisonBranches k xs
  branches.sum / branches.length

theorem comparisonBranches_length (k : Nat) (xs : List Nat) :
    (comparisonBranches k xs).length = max 1 xs.length := by
  cases xs <;> simp [comparisonBranches, program]

theorem meanComparisons_eq (k : Nat) (xs : List Nat) :
    meanComparisons k xs = (program xs.length k xs).mean (fun r => r.comparisons) := by
  unfold meanComparisons comparisonBranches
  cases program xs.length k xs <;> simp [Choices.mean, List.sum_ofFn]

/-- Completed paths have product weights, so a simple mean over leaves would
change the law when different pivots produce different recursion trees. -/
theorem meanComparisons_eq_expectation (k : Nat) (xs : List Nat) :
    meanComparisons k xs = (program xs.length k xs).expectation (fun r => r.comparisons) := by
  rw [Choices.expectation_eq_mean, meanComparisons_eq]

theorem meanComparisons_le (k : Nat) (xs : List Nat) :
    meanComparisons k xs ≤ 8 * xs.length := by
  rw [meanComparisons_eq]
  have h := expectedComparisons_linear k xs
  unfold expectedComparisons at h
  exact_mod_cast h

end CLRS.Experiments.Selection
