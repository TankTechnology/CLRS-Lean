import CLRSLean.Experiments.Objectives
import CLRSLean.Experiments.Replay

/-!
# Lloyd iteration with a materialized distance table

Compute each squared distance once per round. Resolve ties by index as in
the chapter. Materialize one membership filter and one mean per center.
The measurements count distance cells, membership tests and mean evaluations.
They exclude minimizer comparisons, sums within a mean, allocation and bit costs.
-/

namespace CLRS.Experiments.Lloyd
open CLRS.KMeans CLRS.KMeans.Rational Finset

variable {n k : Nat}

def best (ds : Vector ℚ k) (hk : 0 < k) : Fin k :=
  let winners := univ.filter fun i : Fin k => ∀ j : Fin k, ds.get i ≤ ds.get j
  winners.min' (by
    obtain ⟨i, hi, h⟩ := univ.exists_min_image ds.get ⟨⟨0, hk⟩, mem_univ _⟩
    exact ⟨i, mem_filter.mpr ⟨hi, fun j => h j (mem_univ j)⟩⟩)

theorem best_eq (p : ℚ) (c : Fin k → ℚ) (hk : 0 < k) :
    best (Vector.ofFn fun j => (p - c j)^2) hk = nearest c p hk := by
  unfold best nearest minimizers
  simp only [Vector.get_ofFn]

structure Round (n k : Nat) where
  state : Clustering n k ℚ
  distances : Nat
  tests : Nat
  means : Nat

def step (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) : Round n k :=
  let ds := Vector.ofFn fun i => Vector.ofFn fun j => (p i - C.centroid j)^2
  let labels := Vector.ofFn fun i => best (ds.get i) hk
  let groups := Vector.ofFn fun j : Fin k => univ.filter fun i : Fin n => labels.get i = j
  let centers := Vector.ofFn fun j => (∑ i ∈ groups.get j, p i) / (groups.get j).card
  ⟨⟨labels.get, centers.get⟩, ds.toArray.size * k, groups.toArray.size * n,
   centers.toArray.size⟩

theorem step_eq (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) :
    step p hk C = ⟨update p (assign p C hk), n*k, k*n, k⟩ := by
  unfold step
  dsimp only
  simp only [Vector.get_ofFn, Vector.size_toArray, best_eq, update, assign, cluster]
  congr 2 <;> funext i <;> exact Vector.get_ofFn _ _

def execute (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) :
    Nat → Round n k × List ℚ
  | 0 => (⟨C, 0, 0, 0⟩, [objective p C])
  | m + 1 =>
    let (prev, log) := execute p hk C m
    let curr := step p hk prev.state
    (⟨curr.state, prev.distances + curr.distances, prev.tests + curr.tests,
      prev.means + curr.means⟩, log ++ [objective p curr.state])

theorem execute_spec (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : Nat) :
    execute p hk C m = (⟨run p hk C m, m*(n*k), m*(k*n), m*k⟩, history p hk C m) := by
  induction m with
  | zero => simp [execute, run, history, snapshots]
  | succ m ih =>
    rw [execute, ih]
    simp only [step_eq, history_eq, run, Nat.succ_mul]
    conv => rhs; arg 2; rw [List.ofFn_succ']
    simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last, run]

theorem correct (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : Nat) :
    (execute p hk C m).1.state = run p hk C m ∧
    (execute p hk C m).2 = history p hk C m ∧ (execute p hk C m).2.Pairwise (· ≥ ·) := by
  rw [execute_spec]
  exact ⟨rfl, rfl, history_nonincreasing _ _ _ _⟩

def work (w : Round n k) := w.distances + w.tests + w.means

theorem cost (p : Fin n → ℚ) (hk : 0 < k) (C : Clustering n k ℚ) (m : Nat) :
    work (execute p hk C m).1 = m * (2*n*k + k) := by
  rw [execute_spec]
  simp only [work]
  ring

end CLRS.Experiments.Lloyd

namespace CLRS.Experiments.Replay
open Lloyd CLRS.KMeans

def lloydSample (title : String) (points centers : List ℚ)
    (hk : 0 < centers.length) (steps : Nat) : Sample :=
  let C : Clustering points.length centers.length ℚ := ⟨fun _ => ⟨0, hk⟩, centers.get⟩
  let r := execute points.get hk C steps
  let w := r.1
  let log := r.2
  let frames := log.zipIdx.map fun (value, i) =>
    Frame.mk s!"After {i} iterations" [toString value]
      (if i = 0 then "Initial squared error. All points start in cluster zero."
      else "Squared error after assignment and averaging. A tie goes to the first center.")
  let cs := List.ofFn w.state.centroid
  ⟨title, s!"Points {points} · centers {centers} · {steps} iterations",
    s!"Centers {cs} · {w.distances} distances · {w.tests} membership tests · {w.means} means",
    frames, exactWork (work w) (steps * (2 * points.length * centers.length + centers.length))
      "distance cells, tests and means" "m(2nk + k)" (cost points.get hk C steps)⟩

def lloydLab : Lab :=
  ⟨"kmeans", "Can a tie or an empty cluster increase the objective?",
    "Squared error is nonincreasing. The work budget counts cells, membership tests and means.",
    [lloydSample "Ties and an empty cluster" [1,1,0] [0,2] (by decide) 3,
     lloydSample "Separated groups" [1,2,8,9] [1,9] (by decide) 2,
     lloydSample "No update" [3,7] [5] (by decide) 0,
     lloydSample "Fractional coordinates" [1/3,2/3,2] [0,1] (by decide) 2]⟩

end CLRS.Experiments.Replay
