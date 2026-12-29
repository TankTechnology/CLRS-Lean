import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.IndexedMin
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.ArrayPrim.Correctness

/-!
# Prim with an indexed tournament queue

A fixed slot per vertex avoids searching for the address of a decreased
key. The stored adjacency rows, cell updates and parent invariant are
shared with array Prim. Only the proof uses a hypothetical scan to transfer
the light-edge lemma, with the tournament winner first to resolve ties.

Work counts initialized cells, settled vertices, adjacency visits and
tournament update frames. Reading a cached winner, mapping identifiers
and traversing that list during synchronization have no separate charge.
Every relaxation visit makes at most one key test
and one cell write. Array allocation, copying, the input representation,
weight internals and bit costs are outside this model.
-/

namespace CLRS.MST.ExecutablePrim.ArrayPrim.Indexed

open Finset CLRS.IndexedQueue

variable {n : ℕ} {E : Type}

def key (q : Cells n E) (v : Fin n) : Option Key :=
  if (read q v).active then some (read q v).key else none

theorem off_row (w : E → Nat) (q : Cells n E) (es : List (Fin n × E))
    (v : Fin n) (hv : v ∉ es.map Prod.fst) :
    read (relaxAll w q es).cells v = read q v := by
  induction es generalizing q with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨u,e⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    simp only [relaxAll, ih _ hv.2]
    simp only [relax]
    split_ifs <;> simp [Ne.symm hv.1]

theorem winner {q : Cells n E} {t : Heap n Key} (h : t.Represents (key q))
    {u : Fin n} {k : Key} (hw : t.best = some (u,k)) :
    (read q u).active = true ∧
      (scan q (u :: List.finRange n)).choice = some (u,read q u) := by
  obtain ⟨hu, hm⟩ := h.minimum hw
  simp [key] at hu
  refine ⟨hu.1, ?_⟩
  rw [scan]
  cases hs : (scan q (List.finRange n)).choice with
  | none => simp [hu.1]
  | some p =>
    obtain ⟨v,c⟩ := p
    obtain ⟨_,rfl,hv,_⟩ := scan_some _ _ _ _ hs
    have hle := hm v (read q v).key (by simp [key, hv])
    simp [hu.1, hu.2, hle]

variable [LinearOrder E] {G : FiniteGraph (Fin n) E}

def touched (adj : Adjacency G) (u : Fin n) := u :: adj.rows[u.val].map Prod.fst

theorem refresh (adj : Adjacency G) (w : E → Nat) {q : Cells n E}
    {t : Heap n Key} (h : t.Represents (key q)) (u : Fin n) :
    (t.sync (key (advance adj w q u).cells) (touched adj u)).1.Represents
      (key (advance adj w q u).cells) := by
  apply h.sync
  intro v hv
  simp only [touched, List.mem_cons, not_or] at hv
  simp only [key, advance, off_row _ _ _ _ hv.2, deactivate_active, deactivate_key,
    if_neg (Ne.symm hv.1)]

def run (adj : Adjacency G) (w : E → Nat) :
    ℕ → Cells n E → Heap n Key → List E × ℕ
  | 0, _, _ => ([],0)
  | fuel+1, q, t =>
    match t.best with
    | none => ([],0)
    | some (u,_) =>
      match (read q u).parent with
      | none => ([],0)
      | some e =>
        let a := advance adj w q u
        let b := t.sync (key a.cells) (touched adj u)
        let r := run adj w fuel a.cells b.1
        (e :: r.1, 1 + a.edgeVisits + b.2 + r.2)

def execute (adj : Adjacency G) (w : E → Nat) (root : Fin n) : List E × ℕ :=
  let q := initialCells n
  let a := advance adj w q.1 root
  let b := Heap.build (key a.cells)
  let r := run adj w n a.cells b.1
  (r.1, q.2 + 1 + a.edgeVisits + b.2 + r.2)

def price (adj : Adjacency G) (u : Fin n) : ℕ :=
  (1 + (adj.rows[u.val]).length) * (Nat.clog 2 n + 2)

theorem run_work (adj : Adjacency G) (w : E → Nat) (fuel : ℕ)
    (q : Cells n E) (t : Heap n Key) (h : t.Represents (key q)) :
    (run adj w fuel q t).2 ≤ remaining (price adj) q := by
  induction fuel generalizing q t with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [run]
    cases hw : t.best with
    | none => exact Nat.zero_le _
    | some z =>
      obtain ⟨u,k⟩ := z
      dsimp only
      cases hp : (read q u).parent with
      | none => exact Nat.zero_le _
      | some e =>
        have hu := (winner h hw).1
        have he := ih _ _ (refresh adj w h u)
        rw [remaining_advance] at he
        rw [← remaining_deactivate _ _ _ hu, Nat.add_comm _ (price adj u)]
        refine Nat.add_le_add ?_ he
        simp only [advance, (relaxAll_counts w _ _).1, Heap.sync_work, touched,
          List.length_cons, List.length_map, price]
        exact le_of_eq (by ring)

/-- No connectedness or optimality premise is needed for the cost theorem. -/
theorem execute_cost_le (adj : Adjacency G) (w : E → Nat) (root : Fin n) :
    (execute adj w root).2 ≤ (2*n + 2*G.edges.card) * (Nat.clog 2 n + 2) := by
  have hw := run_work adj w n (advance adj w (initialCells n).1 root).cells _
    (Heap.build_rep _)
  rw [remaining_advance] at hw
  have hall : remaining (price adj) (initialCells (E := E) n).1 =
      (n + 2*G.edges.card) * (Nat.clog 2 n + 2) := by
    simp [remaining, price, ← Finset.sum_mul, Finset.sum_add_distrib, adj.total_length]
  rw [← remaining_deactivate _ _ root (by simp)] at hall
  have hp : 1 + (adj.rows[root.val]).length ≤ price adj root :=
    Nat.le_mul_of_pos_right _ (by omega)
  simp only [execute, initialCells_writes, advance, (relaxAll_counts w _ _).1, Heap.build_work] at *
  nlinarith

/-- Sufficient fuel constructs both the light-edge trace and terminal coverage. -/
theorem run_correct {G : FiniteGraph (Fin n) E} (adj : Adjacency G)
    (C : ComponentOracle G.toGraph) (w : E → Nat) (root : Fin n)
    (hexact : ExactComponentOracle G.toGraph C)
    (hall : ∀ A f, G.toGraph.Crosses (C.component A root) f → f ∈ G.edges)
    (hroot : root ∈ G.vertices) (hconnected : G.Spans G.edges)
    (fuel : Nat) (A : Finset E) (q : Cells n E) (t : Heap n Key)
    (hq : t.Represents (key q))
    (hinv : Invariant adj w (C.component A root) q)
    (hA : ∀ f ∈ A, G.src f ∈ C.component A root ∧ G.dst f ∈ C.component A root)
    (hfuel : (G.vertices \ C.component A root).card ≤ fuel) :
    G.PrimTrace C w root (run adj w fuel q t).1 A ∧
      G.vertices ⊆ C.component (prim (run adj w fuel q t).1 A) root := by
  induction fuel generalizing A q t with
  | zero =>
    refine ⟨trivial, ?_⟩
    have hz : G.vertices \ C.component A root = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp hz
  | succ fuel ih =>
    cases hw : t.best with
    | none =>
      have hs : (scan q (List.finRange n)).choice = none := by
        apply (scan_none _ _).2
        intro v _
        simpa [key] using hq.no_live hw v
      have hc := hinv.stop_covers _ (by simp) root hroot (C.mem_self A root)
        hconnected (Or.inl hs)
      simpa [run, hw, prim] using And.intro (show G.PrimTrace C w root [] A from trivial) hc
    | some pair =>
      rcases pair with ⟨u,k⟩
      have hs := (winner hq hw).2
      have hfull : ∀ v, v ∈ u :: List.finRange n := by simp
      cases hp : (read q u).parent with
      | none =>
        have hc := hinv.stop_covers _ hfull root hroot (C.mem_self A root)
          hconnected (Or.inr ⟨u,_,hs,hp⟩)
        simpa [run, hw, hp, prim] using And.intro (show G.PrimTrace C w root [] A from trivial) hc
      | some e =>
        obtain ⟨he,hcross,houtside,hlight⟩ := hinv.selected _ hfull hs hp
        have hcomp : C.component (insert e A) root = insert u (C.component A root) := by
          rw [component_insert_crossing hexact hcross hA, houtside]
        have hnext : Invariant adj w (C.component (insert e A) root)
            (advance adj w q u).cells := by
          rw [hcomp]
          exact advance_invariant adj w _ q u hinv
        have hnextA : ∀ f ∈ insert e A,
            G.src f ∈ C.component (insert e A) root ∧ G.dst f ∈ C.component (insert e A) root := by
          intro f hf
          rw [hcomp]
          rcases mem_insert.mp hf with rfl | hf
          · simpa [houtside] using endpoints_insert hcross
          · exact ⟨mem_insert_of_mem (hA f hf).1, mem_insert_of_mem (hA f hf).2⟩
        have hprogress := crossing_uncovered_lt hexact he hcross
        have rest := ih (insert e A) (advance adj w q u).cells _
          (refresh adj w hq u) hnext hnextA (by omega)
        constructor
        · simp only [run, hw, hp]
          exact ⟨he,hcross,fun f hc => hlight f (hall A f hc) hc,rest.1⟩
        · simpa [run, hw, hp, prim] using rest.2

theorem execute_correct {G : FiniteGraph (Fin n) E} (adj : Adjacency G)
    (C : ComponentOracle G.toGraph) (w : E → Nat) (root : Fin n)
    (hexact : ExactComponentOracle G.toGraph C)
    (hall : ∀ A f, G.toGraph.Crosses (C.component A root) f → f ∈ G.edges)
    (hroot : root ∈ G.vertices) (hconnected : G.Spans G.edges) :
    G.PrimTrace C w root (execute adj w root).1 ∅ ∧
      G.vertices ⊆ C.component (prim (execute adj w root).1 ∅) root := by
  have hinv : Invariant adj w (C.component ∅ root)
      (advance adj w (initialCells n).1 root).cells := by
    rw [component_empty C hexact root]
    simpa using advance_invariant adj w ∅ (initialCells n).1 root (initialCells_invariant adj w)
  apply run_correct adj C w root hexact hall hroot hconnected n ∅ _ _ (Heap.build_rep _) hinv
  · simp
  · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)

/-- The same indexed execution is a minimum spanning tree. -/
theorem execute_minimum_spanning_tree {G : FiniteGraph (Fin n) E} (adj : Adjacency G)
    (C : ComponentOracle G.toGraph) (w : E → Nat) (root : Fin n)
    (hexact : ExactComponentOracle G.toGraph C)
    (hall : ∀ A f, G.toGraph.Crosses (C.component A root) f → f ∈ G.edges)
    (hroot : root ∈ G.vertices) (hconnected : G.Spans G.edges) :
    G.IsMinimumSpanningTree w (prim (execute adj w root).1 ∅) := by
  have hc := execute_correct adj C w root hexact hall hroot hconnected
  exact minimum_spanning_tree_of_trace_covers hexact hroot hconnected hc.1 hc.2

end CLRS.MST.ExecutablePrim.ArrayPrim.Indexed
