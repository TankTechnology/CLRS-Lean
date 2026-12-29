import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.IndexedMin
import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra.SparseRows
import CLRSLean.FourthEdition.Chapter_23.Section_23_3_Johnsons_Algorithm.DijkstraCore

/-!
# Sparse Dijkstra with an indexed tournament queue

The program takes indexed adjacency lists, a weight oracle and a source.
It pre-settles the source by visiting its row once. Every later step consumes
a cached minimum, visits its row and refreshes precisely the slots for that
vertex and its neighbors. Infinity is a live key for unreachable vertices.

The counter charges one unit per initialized cell, settlement, edge visit,
and tournament update frame. Root and sibling winner reads and the second
row traversal for synchronization have no separate charge.
Indexed vector operations and real arithmetic
are primitives. The abstract settled set and shortest-distance witnesses
appear only in the proof.
-/

namespace CLRS.Chapter24.WeightedGraph
open CLRS.IndexedQueue
variable {n : ℕ} {G : WeightedGraph (Fin n)}

theorem SparseRows.total (rows : SparseRows G) :
    ∑ u : Fin n, (rows.data[u.val]).length = G.edges.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (s := G.edges) (by intro x _; simp)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← List.toFinset_card_of_nodup (rows.nodup u)]
  apply Finset.card_bij (fun v _ => (u,v))
  · intro v hv
    simp [← rows.mem, List.mem_toFinset.mp hv]
  · simp
  · rintro ⟨x,y⟩ h
    simp only [Finset.mem_filter] at h
    have he : x = u := h.2
    subst x; exact ⟨y, by simpa [rows.mem] using h.1, rfl⟩

namespace Sparse
noncomputable section

abbrev D := WithTop ℝ
structure Cell where
  active : Bool
  dist : D

abbrev Cells (n : ℕ) := Vector Cell n

def read (q : Cells n) (v : Fin n) : Cell := q[v.val]
def write (q : Cells n) (u : Fin n) (c : Cell) : Cells n := q.set u.val c

@[simp] theorem read_write (q : Cells n) (u v : Fin n) (c : Cell) :
    read (write q u c) v = if u = v then c else read q v := by
  simp only [read, write, Vector.getElem_set]
  simp [Fin.ext_iff]

def key (q : Cells n) (v : Fin n) : Option D :=
  if (read q v).active then some (read q v).dist else none

def view (q : Cells n) : DijkstraState (Fin n) :=
  ⟨Finset.univ.filter (fun v => (read q v).active = false), fun v => (read q v).dist⟩

@[simp] theorem mem_view (q : Cells n) (v : Fin n) :
    v ∈ (view q).S ↔ (read q v).active = false := by simp [view]

def visit (edit : Fin n → D → D) (q : Cells n) : List (Fin n) → Cells n × ℕ
  | [] => (q,0)
  | v :: vs =>
    let c := read q v
    let r := visit edit (write q v { c with dist := edit v c.dist }) vs
    (r.1, r.2 + 1)

@[simp] theorem visit_work (edit : Fin n → D → D) (q : Cells n) (xs : List (Fin n)) :
    (visit edit q xs).2 = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons v vs ih => simp [visit, ih]

theorem read_visit (edit : Fin n → D → D) (q : Cells n) {xs : List (Fin n)}
    (hx : xs.Nodup) (v : Fin n) :
    read (visit edit q xs).1 v =
      if v ∈ xs then { read q v with dist := edit v (read q v).dist } else read q v := by
  induction xs generalizing q with
  | nil => simp [visit]
  | cons u us ih =>
    obtain ⟨hu,hs⟩ := List.nodup_cons.mp hx
    by_cases he : u = v
    · subst v; simp [visit, ih _ hs, hu]
    · simp [visit, ih _ hs, he, Ne.symm he]

def start (rows : SparseRows G) (s : Fin n) : Cells n × ℕ :=
  let q := write (Vector.replicate n ⟨true,⊤⟩) s ⟨false,0⟩
  let r := visit (fun v _ => if v = s then 0 else G.w s v) q rows.data[s.val]
  (r.1, n + 1 + r.2)

def advance (rows : SparseRows G) (q : Cells n) (u : Fin n) : Cells n × ℕ :=
  let c := read q u
  let r := visit (fun v d => min d (c.dist + (G.w u v : D)))
    (write q u {c with active := false}) rows.data[u.val]
  (r.1, 1 + r.2)

theorem view_start (rows : SparseRows G) (s : Fin n) :
    view (start rows s).1 = G.dijkstraInit s := by
  unfold view dijkstraInit
  congr 1
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, start,
      read_visit _ _ (rows.nodup s), read_write]
    by_cases h : s = v
    · subst v; split <;> simp
    · split <;> simp [Ne.symm h, read]
  · funext v
    simp only [start, read_visit _ _ (rows.nodup s), rows.mem, read_write]
    by_cases h : s = v
    · subst v; split <;> simp
    · split_ifs <;> simp_all [read]

theorem view_advance (rows : SparseRows G) (q : Cells n) (u : Fin n) :
    view (advance rows q u).1 = G.dijkstraSettle (view q) u := by
  unfold view dijkstraSettle
  congr 1
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      advance, read_visit _ _ (rows.nodup u), read_write]
    by_cases h : u = v
    · subst v; split <;> simp
    · split <;> simp [Ne.symm h]
  · funext v
    simp only [advance, read_visit _ _ (rows.nodup u), rows.mem, read_write]
    by_cases h : u = v
    · subst v; split <;> simp
    · split <;> simp

def touched (rows : SparseRows G) (u : Fin n) := u :: rows.data[u.val]

theorem refresh (rows : SparseRows G) {q : Cells n} {t : Heap n D}
    (h : t.Represents (key q)) (u : Fin n) :
    (t.sync (key (advance rows q u).1) (touched rows u)).1.Represents
      (key (advance rows q u).1) := by
  apply h.sync
  intro v hv
  simp only [touched, List.mem_cons, not_or] at hv
  simp only [key, advance, read_visit _ _ (rows.nodup u), read_write,
    if_neg hv.2, if_neg (Ne.symm hv.1)]

def remaining (q : Cells n) := (view q).Sᶜ

theorem remaining_advance (rows : SparseRows G) (q : Cells n) (u : Fin n) :
    remaining (advance rows q u).1 = (remaining q).erase u := by
  ext v
  simp only [remaining, view_advance, dijkstraSettle, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_erase, not_or, ne_eq]

theorem active_min {q : Cells n} {t : Heap n D} (h : t.Represents (key q))
    {u : Fin n} {k : D} (hw : t.best = some (u,k)) :
    u ∈ remaining q ∧ ∀ y, y ∉ (view q).S → (view q).d u ≤ (view q).d y := by
  obtain ⟨hu, hmin⟩ := h.minimum hw
  simp [key] at hu
  refine ⟨by simp [remaining, hu.1], ?_⟩
  intro y hy
  simp at hy
  change (read q u).dist ≤ (read q y).dist
  rw [hu.2]
  exact hmin y _ (by simp [key, hy])

def run (rows : SparseRows G) : ℕ → Cells n → Heap n D → Cells n × ℕ
  | 0, q, _ => (q,0)
  | fuel+1, q, t =>
    match t.best with
    | none => (q,0)
    | some (u,_) =>
      let p := advance rows q u
      let b := t.sync (key p.1) (touched rows u)
      let r := run rows fuel p.1 b.1
      (r.1, p.2 + b.2 + r.2)

theorem run_correct (rows : SparseRows G) (hnn : G.Nonneg) (s : Fin n)
    (δ : Fin n → D) (hδ : ∀ v, G.IsShortestDist s v (δ v))
    (fuel : ℕ) (q : Cells n) (t : Heap n D) (h : t.Represents (key q))
    (hi : G.DijkstraInvariant hnn s δ hδ (view q)) (hf : (remaining q).card ≤ fuel)
    (v : Fin n) : (read (run rows fuel q t).1 v).dist = δ v := by
  induction fuel generalizing q t with
  | zero =>
    have hm : v ∈ (view q).S := by
      by_contra hn
      have hv : v ∈ remaining q := Finset.mem_compl.mpr hn
      have := Finset.card_pos.mpr ⟨v,hv⟩
      omega
    exact hi.hsettled v hm
  | succ fuel ih =>
    rw [run]
    cases hw : t.best with
    | none =>
      have hv := h.no_live hw v
      exact hi.hsettled v (by simpa [key] using hv)
    | some z =>
      obtain ⟨u,k⟩ := z
      obtain ⟨hu, hmin⟩ := active_min h hw
      refine ih _ _ (refresh rows h u) ?_ ?_
      · rw [view_advance]
        exact G.dijkstraSettle_invariant hnn s δ hδ _ hi u (Finset.mem_compl.mp hu) hmin
      · rw [remaining_advance, Finset.card_erase_of_mem hu]
        omega

def price (rows : SparseRows G) (u : Fin n) : ℕ :=
  (1 + (rows.data[u.val]).length) * (Nat.clog 2 n + 2)

theorem run_work (rows : SparseRows G) (fuel : ℕ) (q : Cells n) (t : Heap n D)
    (h : t.Represents (key q)) :
    (run rows fuel q t).2 ≤ ∑ u ∈ remaining q, price rows u := by
  induction fuel generalizing q t with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [run]
    cases hw : t.best with
    | none => exact Nat.zero_le _
    | some z =>
      obtain ⟨u,k⟩ := z
      have hu := (active_min h hw).1
      have he := ih _ _ (refresh rows h u)
      rw [remaining_advance] at he
      rw [← Finset.sum_erase_add _ _ hu, Nat.add_comm _ (price rows u)]
      refine Nat.add_le_add ?_ he
      simp only [advance, visit_work, Heap.sync_work, touched, List.length_cons, price]
      exact le_of_eq (by ring)

def execute (rows : SparseRows G) (s : Fin n) : Cells n × ℕ :=
  let p := start rows s
  let t := Heap.build (key p.1)
  let r := run rows n p.1 t.1
  (r.1, p.2 + t.2 + r.2)

theorem execute_work (rows : SparseRows G) (s : Fin n) :
    (execute rows s).2 ≤ sparseDijkstraBudget n G.edges.card := by
  have hw := run_work rows n (start rows s).1 _ (Heap.build_rep _)
  have hs : remaining (start rows s).1 = Finset.univ.erase s := by
    ext v
    simp [remaining, view_start, dijkstraInit]
  rw [hs] at hw
  have hall : ∑ u : Fin n, price rows u = (n + G.edges.card) * (Nat.clog 2 n + 2) := by
    simp [price, ← Finset.sum_mul, Finset.sum_add_distrib, rows.total]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)] at hall
  have hp : 1 + (rows.data[s.val]).length ≤ price rows s :=
    Nat.le_mul_of_pos_right _ (by omega)
  simp only [execute, Heap.build_work, start, visit_work, sparseDijkstraBudget] at *
  nlinarith

end
end Sparse

/-- Distances stored in the final vector, paired with work from the same run. -/
noncomputable def sparseDijkstra (G : WeightedGraph (Fin n)) (rows : SparseRows G)
    (s : Fin n) : (Fin n → WithTop ℝ) × ℕ :=
  let r := Sparse.execute rows s
  (fun v => (Sparse.read r.1 v).dist, r.2)

theorem sparseDijkstra_correct (G : WeightedGraph (Fin n)) (rows : SparseRows G)
    (hnn : G.Nonneg) (s v : Fin n) :
    G.IsShortestDist s v ((G.sparseDijkstra rows s).1 v) := by
  have hδ := G.relaxDist_isShortestDist (G.noNegCycle_of_nonneg hnn) s
  have hi := G.dijkstraInit_invariant hnn s _ hδ
  rw [← Sparse.view_start rows s] at hi
  have hf : (Sparse.remaining (Sparse.start rows s).1).card ≤ n := by
    simpa using Finset.card_le_univ (Sparse.remaining (Sparse.start rows s).1)
  have he : (G.sparseDijkstra rows s).1 v = G.relaxDist s (Fintype.card (Fin n) - 1) v :=
    Sparse.run_correct rows hnn s _ hδ n _ _ (Heap.build_rep _) hi hf v
  rw [he]
  exact hδ v

theorem sparseDijkstra_cost_le (G : WeightedGraph (Fin n)) (rows : SparseRows G)
    (s : Fin n) :
    (G.sparseDijkstra rows s).2 ≤ sparseDijkstraBudget n G.edges.card :=
  Sparse.execute_work rows s

end CLRS.Chapter24.WeightedGraph
