import CLRSLean.FourthEdition.Chapter_22.Section_22_1_Bellman_Ford.SourceRelative
import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra.Sparse
import CLRSLean.FourthEdition.Chapter_23.Section_23_3_Johnsons_Algorithm

/-!
# 23.3. Johnson's algorithm with a checked super-source

The super-source reaches every vertex, so its Bellman–Ford call detects
negative cycles in every component of the original graph. If the call
succeeds, its stored table serves as the potential for a single reweighted
graph. Reweighting preserves adjacency, allowing every source to share the
same sparse input rows.

The outer loop runs sparse Dijkstra once per source using the indexed
priority queue. The inner loop restores original
distances and writes them into a vector, including infinity for unreachable
targets. The matrix type records both dimensions.
-/

noncomputable section

namespace CLRS.Chapter24.WeightedGraph

section SuperSource
variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

theorem isWalkFrom_johnson_lift {s v : V} {p : List V} (hp : G.IsWalkFrom s v p) :
    G.johnsonAugmentedGraph.IsWalkFrom (some s) (some v) (p.map some) := by
  refine ⟨?_, by simp [hp.head], by simp [hp.last]⟩
  simp [List.isChain_map, Adj]
  exact hp.chain

theorem walkWeight_johnson_lift (p : List V) :
    walkWeight G.johnsonAugmentedGraph.w (p.map some) = walkWeight G.w p := by
  induction p with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, walkWeight_cons_cons] at ih ⊢
      rw [ih]
      rfl

theorem noNegCycle_johnsonAugmentedGraph_iff :
    G.johnsonAugmentedGraph.NoNegCycle ↔ G.NoNegCycle := by
  refine ⟨?_, G.noNegCycle_johnsonAugmentedGraph⟩
  intro h v p hp
  rw [← G.walkWeight_johnson_lift p]
  exact h _ _ (G.isWalkFrom_johnson_lift hp)

theorem johnson_bellmanFord_eq_none_iff :
    G.johnsonAugmentedGraph.bellmanFord none = none ↔ ¬ G.NoNegCycle := by
  rw [← G.noNegCycle_johnsonAugmentedGraph_iff]
  apply G.johnsonAugmentedGraph.bellmanFord_eq_none_iff_of_reaches_all
  rintro (_ | v)
  · exact ⟨[none], ⟨by simp, rfl, rfl⟩⟩
  · exact ⟨_, G.isWalkFrom_none_some v⟩

theorem johnson_bellmanFord_success (hNC : G.NoNegCycle) :
    G.johnsonAugmentedGraph.bellmanFord none =
      some (G.johnsonAugmentedGraph.shortestDist none) := by
  exact (G.johnsonAugmentedGraph.bellmanFord_eq_some_iff _ _).mpr
    ⟨NoNegCycle.not_reachable _ (G.noNegCycle_johnsonAugmentedGraph hNC), rfl⟩

/-- Read the already computed potential, using a total projection. The default
is unreachable after successful Bellman–Ford, by the direct super-source edges. -/
def potentialOf (d : Option V → WithTop ℝ) (v : V) : ℝ := (d (some v)).untopD 0

theorem potentialOf_eq (hNC : G.NoNegCycle) :
    potentialOf (G.johnsonAugmentedGraph.shortestDist none) = G.johnsonPotential hNC := by
  funext v
  unfold potentialOf shortestDist
  rw [← G.johnsonPotential_eq hNC v, WithTop.untopD_coe]

end SuperSource

variable {n : ℕ} (G : WeightedGraph (Fin n))

/-- Retain exactly the input adjacency lists. Edge weights are adjusted on lookup. -/
def SparseRows.reweight (rows : G.SparseRows) (h : Fin n → ℝ) :
    (G.reweightedGraph h).SparseRows where
  data := rows.data
  mem := rows.mem
  nodup := rows.nodup

namespace SparseJohnson

section Build
variable {α : Type*} (f : Fin n → α × ℕ)

/-- Build a prefix by appending each result once. Each iteration charges
the work reported by the call and one write for the append. -/
def build : (k : ℕ) → k ≤ n → Vector α k × ℕ
  | 0, _ => (#v[], 0)
  | k + 1, hk =>
    let prev := build k (by omega)
    let next := f ⟨k, by omega⟩
    (prev.1.push next.1, prev.2 + next.2 + 1)

theorem build_get (k : ℕ) (hk : k ≤ n) (i : ℕ) (hi : i < k) :
    (build f k hk).1[i] = (f ⟨i, by omega⟩).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · subst i
      simp [build]
    · have hlt : i < k := by omega
      simp only [build, Vector.getElem_push_lt hlt]
      exact ih _ hlt

theorem build_work (k : ℕ) (hk : k ≤ n) :
    (build f k hk).2 = (∑ i : Fin k, (f (i.castLE hk)).2) + k := by
  induction k with
  | zero => simp [build]
  | succ k ih =>
    simp only [build, ih, Fin.sum_univ_castSucc]
    simp [Fin.castLE, Fin.last, add_assoc, add_comm, add_left_comm]
    exact add_comm _ _

def tabulate := build f n le_rfl

@[simp] theorem tabulate_get (i : Fin n) :
    (tabulate f).1[i.val] = (f i).1 := build_get f n le_rfl _ i.isLt

theorem tabulate_work :
    (tabulate f).2 = (∑ i, (f i).2) + n := by
  simp [tabulate, build_work]

end Build


abbrev Matrix (n : ℕ) := Vector (Vector (WithTop ℝ) n) n

variable (rows : G.SparseRows)

def reweightedCall (h : Fin n → ℝ) (s : Fin n) :=
  sparseDijkstra (G.reweightedGraph h) (SparseRows.reweight G rows h) s

/-- Read the computed distances once per target and undo the potential shift. -/
def sourceRow (h : Fin n → ℝ) (s : Fin n) : Vector (WithTop ℝ) n × ℕ :=
  let run := reweightedCall G rows h s
  let result := tabulate (fun v => (run.1 v + (h v : WithTop ℝ) - (h s : WithTop ℝ), 1))
  (result.1, run.2 + result.2)

theorem sourceRow_work (h : Fin n → ℝ) (s : Fin n) :
    (sourceRow G rows h s).2 =
      (reweightedCall G rows h s).2 + 2 * n := by
  simp [sourceRow, tabulate_work, two_mul]

theorem sourceRow_get (hNC : G.NoNegCycle) (s v : Fin n) :
    (sourceRow G rows (G.johnsonPotential hNC) s).1[v.val] =
      G.johnsonAllPairsDist hNC s v := by
  let h := G.johnsonPotential hNC
  let graph := G.reweightedGraph h
  let d := (reweightedCall G rows h s).1
  have hnn : graph.Nonneg := G.johnsonReweightedNonneg hNC
  have hd (x : Fin n) : graph.IsShortestDist s x (d x) :=
    sparseDijkstra_correct graph (SparseRows.reweight G rows h) hnn s x
  have he := graph.dijkstraLoop_correct hnn s d hd (Fintype.card (Fin n)) le_rfl v
  simp only [sourceRow, tabulate_get, johnsonAllPairsDist]
  exact congrArg (fun a : WithTop ℝ => a + (h v : WithTop ℝ) - (h s : WithTop ℝ)) he.symm

def allRows (h : Fin n → ℝ) : Matrix n × ℕ := tabulate (sourceRow G rows h)

theorem allRows_get (hNC : G.NoNegCycle) (s v : Fin n) :
    (allRows G rows (G.johnsonPotential hNC)).1[s.val][v.val] =
      G.johnsonAllPairsDist hNC s v := by
  simp only [allRows, tabulate_get, sourceRow_get]

theorem allRows_work (h : Fin n → ℝ) :
    (allRows G rows h).2 =
      (∑ s, (reweightedCall G rows h s).2) + n * (2 * n + 1) := by
  simp [allRows, tabulate_work, sourceRow_work, Finset.sum_add_distrib, Nat.mul_add, add_assoc]

end SparseJohnson

open SparseJohnson

variable (rows : G.SparseRows)

/-- Run Bellman–Ford from the super-source and run sparse Dijkstra once per
source only on success. Reweighted edge weights are computed on lookup.
The count uses the Bellman–Ford edge-visit model, the sparse Dijkstra model
and explicit matrix writes. It excludes construction of the input graph,
adjacency lists, the augmented edge enumeration and the vertex index. -/
def sparseJohnson : Option (Matrix n) × ℕ :=
  let bf := G.johnsonAugmentedGraph.bellmanFordWithCost none
  match bf.1 with
  | none => (none, bf.2)
  | some d =>
    let result := allRows G rows (potentialOf d)
    (some result.1, bf.2 + result.2)

theorem sparseJohnson_failed (h : ¬ G.NoNegCycle) :
    G.sparseJohnson rows = (none, (n + 1) * (n + G.edges.card)) := by
  have hf := G.johnson_bellmanFord_eq_none_iff.mpr h
  unfold bellmanFord at hf
  simp [sparseJohnson, hf, bellmanFordWithCost_edgeVisits, johnsonAugmentedGraph_edges_card]

theorem sparseJohnson_succeeded (hNC : G.NoNegCycle) :
    G.sparseJohnson rows =
      (some (allRows G rows (G.johnsonPotential hNC)).1,
        (n + 1) * (n + G.edges.card) +
        (allRows G rows (G.johnsonPotential hNC)).2) := by
  have hs := G.johnson_bellmanFord_success hNC
  unfold bellmanFord at hs
  simp [sparseJohnson, hs, bellmanFordWithCost_edgeVisits, johnsonAugmentedGraph_edges_card,
    G.potentialOf_eq hNC]

theorem sparseJohnson_eq_none_iff : (G.sparseJohnson rows).1 = none ↔ ¬ G.NoNegCycle := by
  by_cases hNC : G.NoNegCycle
  · simp [sparseJohnson_succeeded G rows hNC, hNC]
  · simp [sparseJohnson_failed G rows hNC, hNC]

theorem sparseJohnson_success_spec {result : Matrix n} (hr : (G.sparseJohnson rows).1 = some result) :
    G.NoNegCycle ∧ ∀ s v : Fin n, G.IsShortestDist s v result[s.val][v.val] := by
  have hNC : G.NoNegCycle := by
    by_contra hn
    rw [sparseJohnson_failed G rows hn] at hr
    contradiction
  rw [sparseJohnson_succeeded G rows hNC] at hr
  obtain rfl := Option.some.inj hr
  refine ⟨hNC, ?_⟩
  intro s v
  rw [allRows_get]
  exact G.johnsonAllPairsDist_correct hNC s v

/-- On valid input, a retained matrix agrees entrywise with the mathematical
Johnson algorithm, independently of ties in the queue. -/
theorem sparseJohnson_read (hNC : G.NoNegCycle) :
    ∃ result, (G.sparseJohnson rows).1 = some result ∧
      ∀ s v : Fin n, result[s.val][v.val] = G.johnsonAllPairsDist hNC s v := by
  rw [sparseJohnson_succeeded G rows hNC]
  exact ⟨_, rfl, allRows_get G rows hNC⟩

/-- On success the count includes one complete super-source pass, the sum
of the actual single-source runs, two operations per restored cell and a
write per row. Inputs, including certified adjacency lists, are supplied. -/
theorem sparseJohnson_cost_eq (hNC : G.NoNegCycle) :
    (G.sparseJohnson rows).2 = (n + 1) * (n + G.edges.card) +
      ((∑ s, (reweightedCall G rows (G.johnsonPotential hNC) s).2) +
        n * (2 * n + 1)) := by
  rw [sparseJohnson_succeeded G rows hNC]
  exact congrArg (_ + ·) (allRows_work G rows _)

def sparseJohnsonBudget (n m : ℕ) :=
  (n + 1) * (n + m) + n * (sparseDijkstraBudget n m + 2 * n + 1)

theorem sparseJohnson_cost_le : (G.sparseJohnson rows).2 ≤ sparseJohnsonBudget n G.edges.card := by
  by_cases hNC : G.NoNegCycle
  · rw [sparseJohnson_cost_eq G rows hNC]
    have hsum : (∑ s, (reweightedCall G rows (G.johnsonPotential hNC) s).2) ≤
        n * sparseDijkstraBudget n G.edges.card := by
      calc
        _ ≤ ∑ _s : Fin n, sparseDijkstraBudget n G.edges.card :=
          Finset.sum_le_sum fun s _ => sparseDijkstra_cost_le (G.reweightedGraph (G.johnsonPotential hNC))
            (SparseRows.reweight G rows (G.johnsonPotential hNC)) s
        _ = n * sparseDijkstraBudget n G.edges.card := by simp
    unfold sparseJohnsonBudget
    rw [add_assoc (sparseDijkstraBudget _ _), Nat.mul_add n (sparseDijkstraBudget _ _)]
    exact Nat.add_le_add_left (Nat.add_le_add_right hsum _) _
  · rw [sparseJohnson_failed G rows hNC]
    exact Nat.le_add_right _ _

/-- A uniform bound of order {lit}`n(n+m) log n` for nonempty graphs. -/
theorem sparseJohnsonBudget_le {n : ℕ} (hn : 0 < n) (m : ℕ) :
    sparseJohnsonBudget n m ≤ 4 * n * (n + m) * (Nat.clog 2 n + 3) := by
  unfold sparseJohnsonBudget sparseDijkstraBudget
  have h₁ : n ≤ n * n := Nat.le_mul_of_pos_right _ hn
  have h₂ : m ≤ n * m := Nat.le_mul_of_pos_left _ hn
  nlinarith [Nat.zero_le (n * n * Nat.clog 2 n), Nat.zero_le (n * m * Nat.clog 2 n)]

end CLRS.Chapter24.WeightedGraph
