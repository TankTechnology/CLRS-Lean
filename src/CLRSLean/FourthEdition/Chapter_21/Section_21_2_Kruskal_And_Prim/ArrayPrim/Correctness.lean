import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.ArrayPrim.Execution
import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S2_StatefulKruskal

/-!
# Incremental array Prim constructs an MST

The proof follows the stored queue invariant and the real chosen parent edges.
The component oracle is used only in propositions, never by this execution.
Connectedness and the existing all-edge-label closure condition are graph
assumptions. No completed certificate, spanning conclusion, or operation-count
premise is supplied by a caller.
-/
namespace CLRS.MST.ExecutablePrim.ArrayPrim
open Finset
variable {n : Nat} {E : Type} [LinearOrder E]

/-- On a connected graph there must be a finite key until the cut is exhausted. -/
theorem Invariant.covers_of_stop {G : FiniteGraph (Fin n) E} {adj : Adjacency G}
    {w : E → Nat} {S : Finset (Fin n)} {q : Cells n E} (h : Invariant adj w S q)
    (root : Fin n) (hroot : root ∈ G.vertices) (hrS : root ∈ S)
    (hconnected : G.Spans G.edges)
    (hstop : (∀ v, (read q v).active = false) ∨
      ∃ u, IsMinimum q u ∧ (read q u).parent = none) :
    G.vertices ⊆ S := by
  intro v hv
  by_contra hvS
  obtain ⟨e,he,hcross⟩ := Graph.connected_crosses_cut
    (hconnected root hroot v hv) hrS hvS
  obtain ⟨x,hx,hkey⟩ := h.crossing_key he hcross
  rcases hstop with hn | ⟨u,hu,hp⟩
  · simp [hn x] at hx
  · have hm := (hu.2 x hx).trans hkey
    rw [h.none_key u hp] at hm
    simp at hm

theorem Invariant.stop_covers {G : FiniteGraph (Fin n) E} {adj : Adjacency G}
    {w : E → Nat} {S : Finset (Fin n)} {q : Cells n E} (h : Invariant adj w S q)
    (indices : List (Fin n)) (hfull : ∀ v, v ∈ indices)
    (root : Fin n) (hroot : root ∈ G.vertices) (hrS : root ∈ S)
    (hconnected : G.Spans G.edges)
    (hstop : (scan q indices).choice = none ∨ ∃ u c,
      (scan q indices).choice = some (u,c) ∧ c.parent = none) :
    G.vertices ⊆ S := by
  apply h.covers_of_stop root hroot hrS hconnected
  rcases hstop with hn | ⟨u,c,hs,hp⟩
  · exact Or.inl fun v => (scan_none q indices).1 hn v (hfull v)
  · obtain ⟨rfl,hu⟩ := scan_minimum hfull hs
    exact Or.inr ⟨u,hu,hp⟩

omit [LinearOrder E] in
theorem endpoints_insert {G : Graph (Fin n) E} {S : Finset (Fin n)} {e : E}
    (hc : G.Crosses S e) :
    G.src e ∈ insert (outsideVertex G S e) S ∧
      G.dst e ∈ insert (outsideVertex G S e) S := by
  rcases hc with hc | hc <;> simp [outsideVertex, hc.1, hc.2]

/-- A finite minimum gives a light edge, preserves the cut invariant and
decreases the number of uncovered vertices, independently of the queue. -/
theorem Invariant.advance_minimum {G : FiniteGraph (Fin n) E} {adj : Adjacency G}
    {C : ComponentOracle G.toGraph} {w : E → Nat} {root u : Fin n}
    {A : Finset E} {q : Cells n E} {e : E}
    (hinv : Invariant adj w (C.component A root) q)
    (hexact : ExactComponentOracle G.toGraph C)
    (hall : ∀ f, G.toGraph.Crosses (C.component A root) f → f ∈ G.edges)
    (hA : ∀ f ∈ A, G.src f ∈ C.component A root ∧ G.dst f ∈ C.component A root)
    (hu : IsMinimum q u) (hp : (read q u).parent = some e) :
    e ∈ G.edges ∧ G.toGraph.Crosses (C.component A root) e ∧
    (∀ f, G.toGraph.Crosses (C.component A root) f → w e ≤ w f) ∧
    Invariant adj w (C.component (insert e A) root) (advance adj w q u).cells ∧
    (∀ f ∈ insert e A, G.src f ∈ C.component (insert e A) root ∧
      G.dst f ∈ C.component (insert e A) root) ∧
    (G.vertices \ C.component (insert e A) root).card < (G.vertices \ C.component A root).card := by
  obtain ⟨he,hcross,houtside,hlight⟩ := hinv.selected_minimum hu hp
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
  exact ⟨he, hcross, fun f hc => hlight f (hall f hc) hc, hnext, hnextA, hprogress⟩

/-- Sufficient fuel constructs both the light-edge trace and terminal coverage. -/
theorem run_correct {G : FiniteGraph (Fin n) E} (adj : Adjacency G)
    (C : ComponentOracle G.toGraph) (w : E → Nat) (root : Fin n)
    (indices : List (Fin n)) (hfull : ∀ v, v ∈ indices)
    (hexact : ExactComponentOracle G.toGraph C)
    (hall : ∀ A f, G.toGraph.Crosses (C.component A root) f → f ∈ G.edges)
    (hroot : root ∈ G.vertices) (hconnected : G.Spans G.edges)
    (fuel : Nat) (A : Finset E) (q : Cells n E)
    (hinv : Invariant adj w (C.component A root) q)
    (hA : ∀ f ∈ A, G.src f ∈ C.component A root ∧ G.dst f ∈ C.component A root)
    (hfuel : (G.vertices \ C.component A root).card ≤ fuel) :
    G.PrimTrace C w root (run adj w indices fuel q).edges A ∧
      G.vertices ⊆ C.component (prim (run adj w indices fuel q).edges A) root := by
  induction fuel generalizing A q with
  | zero =>
    refine ⟨trivial, ?_⟩
    have hz : G.vertices \ C.component A root = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    exact Finset.sdiff_eq_empty_iff_subset.mp hz
  | succ fuel ih =>
    cases hs : (scan q indices).choice with
    | none =>
      have hc := hinv.stop_covers indices hfull root hroot (C.mem_self A root)
        hconnected (Or.inl hs)
      simpa [run, hs, prim] using And.intro (show G.PrimTrace C w root [] A from trivial) hc
    | some pair =>
      rcases pair with ⟨u,c⟩
      obtain ⟨rfl,hu⟩ := scan_minimum hfull hs
      cases hp : (read q u).parent with
      | none =>
        have hc := hinv.covers_of_stop root hroot (C.mem_self A root)
          hconnected (Or.inr ⟨u,hu,hp⟩)
        simpa [run, hs, hp, prim] using And.intro (show G.PrimTrace C w root [] A from trivial) hc
      | some e =>
        obtain ⟨he,hcross,hlight,hnext,hnextA,hprogress⟩ :=
          hinv.advance_minimum hexact (hall A) hA hu hp
        have rest := ih (insert e A) (advance adj w q u).cells hnext hnextA (by omega)
        constructor
        · simp only [run, hs, hp]
          exact ⟨he,hcross,hlight,rest.1⟩
        · simpa [run, hs, hp, prim] using rest.2

/-- The exact component of the empty selected-edge set is the singleton root. -/
theorem component_empty {G : FiniteGraph (Fin n) E} (C : ComponentOracle G.toGraph)
    (hexact : ExactComponentOracle G.toGraph C) (root : Fin n) :
    C.component ∅ root = {root} := by
  ext v
  rw [hexact, Graph.connected_empty_iff]
  simp [eq_comm]

theorem initial_advance_invariant {G : FiniteGraph (Fin n) E} (adj : Adjacency G)
    {C : ComponentOracle G.toGraph} (w : E → Nat) (root : Fin n)
    (hexact : ExactComponentOracle G.toGraph C) :
    Invariant adj w (C.component ∅ root) (advance adj w (initialCells n).1 root).cells := by
  rw [component_empty C hexact root]
  simpa using advance_invariant adj w ∅ (initialCells n).1 root (initialCells_invariant adj w)

theorem execute_correct {G : FiniteGraph (Fin n) E} (adj : Adjacency G)
    (C : ComponentOracle G.toGraph) (w : E → Nat) (root : Fin n)
    (hexact : ExactComponentOracle G.toGraph C)
    (hall : ∀ A f, G.toGraph.Crosses (C.component A root) f → f ∈ G.edges)
    (hroot : root ∈ G.vertices) (hconnected : G.Spans G.edges) :
    G.PrimTrace C w root (execute adj w root).edges ∅ ∧
      G.vertices ⊆ C.component (prim (execute adj w root).edges ∅) root := by
  have hindex := indexPrefix_spec n (Nat.le_refl n)
  have hinv := initial_advance_invariant adj w root hexact
  apply run_correct adj C w root (indexPrefix n n).1
    (fun v => (hindex.2.2 v).2 v.isLt) hexact hall hroot hconnected n ∅ _ hinv
  · simp
  · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)

/-- The same cached-array execution is a minimum spanning tree. -/
theorem execute_minimum_spanning_tree {G : FiniteGraph (Fin n) E} (adj : Adjacency G)
    (C : ComponentOracle G.toGraph) (w : E → Nat) (root : Fin n)
    (hexact : ExactComponentOracle G.toGraph C)
    (hall : ∀ A f, G.toGraph.Crosses (C.component A root) f → f ∈ G.edges)
    (hroot : root ∈ G.vertices) (hconnected : G.Spans G.edges) :
    G.IsMinimumSpanningTree w (prim (execute adj w root).edges ∅) := by
  have hc := execute_correct adj C w root hexact hall hroot hconnected
  exact minimum_spanning_tree_of_trace_covers hexact hroot hconnected hc.1 hc.2

end CLRS.MST.ExecutablePrim.ArrayPrim
