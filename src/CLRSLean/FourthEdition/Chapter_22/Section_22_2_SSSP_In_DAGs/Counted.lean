import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.LinearKosaraju
import CLRSLean.FourthEdition.Chapter_22.Section_22_2_SSSP_In_DAGs
import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra.Sparse

/-!
# Shortest paths from a counted DFS finish stack

One set of duplicate-free outgoing rows supplies both DFS and relaxation.
The DFS stack is already in decreasing finish order. Each row is relaxed once,
including the rows of unreachable vertices. Only the correctness theorem
needs acyclicity. The controller accepts negative weights.

As in the two reused algorithms, row access, vertex sets, table access and
exact arithmetic are primitives. The graph view wraps each certified list
as a finite set using its supplied uniqueness proof. The accounting excludes
the production of the input rows, persistent copies and allocation.
-/

noncomputable section
namespace CLRS.Chapter24.WeightedGraph

variable {n : ℕ} {G : WeightedGraph (Fin n)}

namespace SparseRows

/-- Forget weights, retaining every vertex including the isolated ones. -/
def unweighted (rows : G.SparseRows) : Chapter22.Graph (Fin n) where
  vertices := Finset.univ
  adj u := ⟨rows.data[u.val], rows.nodup u⟩
  adj_sub _ _ := Finset.subset_univ _
  adj_outside := by simp

theorem unweighted_adj (rows : G.SparseRows) (u v : Fin n) :
    rows.unweighted.Adj u v ↔ G.Adj u v := rows.mem u v

theorem unweighted_isDAG (rows : G.SparseRows) :
    rows.unweighted.IsDAG ↔ G.IsAcyclic := by
  have e : rows.unweighted.Adj = G.Adj := by
    funext u v
    exact propext (rows.unweighted_adj u v)
  unfold Chapter22.Graph.IsDAG IsAcyclic
  rw [e]

theorem finish_order (rows : G.SparseRows) (ha : G.IsAcyclic) :
    G.IsTopoOrder rows.unweighted.finishOrderWithCost.1 := by
  obtain ⟨nd, mem, before⟩ :=
    rows.unweighted.finishOrderWithCost_isTopologicalOrder (rows.unweighted_isDAG.mpr ha)
  exact ⟨nd, fun v => (mem v).2 (Finset.mem_univ _),
    fun u v h => before u (Finset.mem_univ _) v ((rows.unweighted_adj u v).2 h)⟩

theorem finish_work (rows : G.SparseRows) :
    rows.unweighted.finishOrderWithCost.2 = 2 * n + G.edges.card := by
  rw [rows.unweighted.finishOrderWithCost_spec.2.2]
  have h : rows.unweighted.edgeCount = G.edges.card := rows.total
  rw [h]
  simp [unweighted]

end SparseRows

namespace DAG

open Sparse

/-- Initialize all distance slots and write the source. -/
def initializeLabels (s : Fin n) : Cells n × ℕ :=
  (write (Vector.replicate n ⟨true, ⊤⟩) s ⟨true, 0⟩, n + 1)

/-- The sparse row operation is shared with Dijkstra. No priority queue,
nonnegativity hypothesis or repeated minimum selection is needed. -/
def pass (rows : G.SparseRows) : List (Fin n) → Cells n → Cells n × ℕ
  | [], q => (q, 0)
  | u :: us, q =>
    let row := advance rows q u
    let rest := pass rows us row.1
    (rest.1, row.2 + rest.2)

theorem pass_spec (rows : G.SparseRows) (order : List (Fin n)) (q : Cells n) :
    (view (pass rows order q).1).d = order.foldl G.relaxFrom (view q).d := by
  induction order generalizing q with
  | nil => rfl
  | cons u us ih =>
    simp only [pass, ih, view_advance, List.foldl_cons]
    congr 1
    funext v
    simp only [dijkstraSettle, relaxFrom, Adj]
    split <;> simp

theorem pass_work (rows : G.SparseRows) (order : List (Fin n)) (q : Cells n) :
    (pass rows order q).2 =
      order.length + (order.map (fun u => rows.data[u.val].length)).sum := by
  induction order generalizing q with
  | nil => simp [pass]
  | cons u us ih =>
    simp only [pass, ih, advance, visit_work, List.length_cons, List.map_cons, List.sum_cons]
    omega

structure Result (n : ℕ) where
  order : List (Fin n)
  labels : Cells n
  work : ℕ

def Result.dist (r : Result n) (v : Fin n) : WithTop ℝ := (read r.labels v).dist

end DAG

/-- Compute the order, relax the sparse rows and retain the combined charge. -/
def countedDAG (G : WeightedGraph (Fin n)) (rows : G.SparseRows) (s : Fin n) : DAG.Result n :=
  let stack := rows.unweighted.finishOrderWithCost
  let init := DAG.initializeLabels s
  let r := DAG.pass rows stack.1 init.1
  ⟨stack.1, r.1, stack.2 + init.2 + r.2⟩

/-- Erasing the stack and counters gives the old relaxation pass on that stack. -/
theorem countedDAG_refines (G : WeightedGraph (Fin n)) (rows : G.SparseRows) (s : Fin n) :
    (G.countedDAG rows s).dist = G.dagRelax s (G.countedDAG rows s).order := by
  change (Sparse.view (DAG.pass rows rows.unweighted.finishOrderWithCost.1
    (DAG.initializeLabels s).1).1).d = _
  rw [DAG.pass_spec, dagRelax_def]
  congr 1
  funext v
  simp only [Sparse.view, DAG.initializeLabels, Sparse.read_write]
  by_cases h : s = v
  · subst v; simp
  · simp [Sparse.read, h, Ne.symm h]

/-- Correctness needs only acyclicity and the sparse input representation. -/
theorem countedDAG_correct (G : WeightedGraph (Fin n)) (rows : G.SparseRows)
    (ha : G.IsAcyclic) (s : Fin n) :
    let r := G.countedDAG rows s
    G.IsTopoOrder r.order ∧ ∀ v, G.IsShortestDist s v (r.dist v) := by
  refine ⟨rows.finish_order ha, fun v => ?_⟩
  rw [G.countedDAG_refines]
  exact G.dagRelax_isShortestDist s (rows.finish_order ha) v

/-- Every legal order computes the same distances, including infinity. -/
theorem countedDAG_eq_of_topo (G : WeightedGraph (Fin n)) (rows : G.SparseRows)
    (s : Fin n) {order : List (Fin n)} (h : G.IsTopoOrder order) :
    (G.countedDAG rows s).dist = G.dagRelax s order := by
  funext v
  have h₁ := (G.countedDAG_correct rows (G.isAcyclic_of_isTopoOrder h) s).2 v
  have h₂ := G.dagRelax_isShortestDist s h v
  apply le_antisymm
  · rcases h₂.2 with ht | ⟨p, hp, he⟩
    · rw [ht]; exact le_top
    · rw [← he]; exact h₁.1 _ hp
  · rcases h₁.2 with ht | ⟨p, hp, he⟩
    · rw [ht]; exact le_top
    · rw [← he]; exact h₂.1 _ hp

/-- DFS root tests, finish pushes, initialization and relaxation charge four
units per vertex, two visits per edge in all, and one source write. -/
theorem countedDAG_work (G : WeightedGraph (Fin n)) (rows : G.SparseRows) (s : Fin n) :
    (G.countedDAG rows s).work = 4 * n + 2 * G.edges.card + 1 := by
  have perm := rows.unweighted.finishOrderWithCost_spec.1
  have len : rows.unweighted.finishOrderWithCost.1.length = n := by
    rw [perm.length_eq]
    simp [SparseRows.unweighted]
  have sum : (rows.unweighted.finishOrderWithCost.1.map
      (fun u => rows.data[u.val].length)).sum = G.edges.card := by
    rw [(perm.map _).sum_eq, ← List.sum_toFinset _ rows.unweighted.vertices.nodup_toList,
      Finset.toList_toFinset]
    exact rows.total
  simp only [countedDAG, DAG.pass_work, rows.finish_work, len, sum, DAG.initializeLabels]
  omega

end CLRS.Chapter24.WeightedGraph
