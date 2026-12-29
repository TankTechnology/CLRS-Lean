import CLRSLean.FourthEdition.Chapter_21.Section_21_2_Kruskal_And_Prim.S2_StatefulKruskal

/-!
# 21.2. Kruskal from an unsorted edge enumeration

A stable merge sort counts one comparison at each two-head decision and
hands its output directly to the stateful union-find scan. The proof of
optimality only compares against crossing edges of actual spanning trees.
Thus unused identifiers in the edge type do not need to appear in the input.

The cost counts comparisons, scan visits and union-find operations. List
allocation, splitting and the representation of the selected set are outside
this counter.
-/

namespace CLRS.MST.StatefulKruskal

variable {E : Type} (w : E → Nat)

/-- Pick the cheaper list head. Equal weights preserve the input order. -/
def mergeEdges : List E → List E → List E × Nat
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if w x ≤ w y then
      let r := mergeEdges xs (y :: ys)
      (x :: r.1, r.2 + 1)
    else
      let r := mergeEdges (x :: xs) ys
      (y :: r.1, r.2 + 1)
termination_by xs ys => xs.length + ys.length

private theorem mergeEdges_spec (xs ys : List E) :
    (mergeEdges w xs ys).1 = xs.merge ys (fun x y => w x ≤ w y) ∧
    (mergeEdges w xs ys).2 ≤ xs.length + ys.length := by
  induction xs, ys using mergeEdges.induct w with
  | case1 ys => simp [mergeEdges]
  | case2 x xs => simp [mergeEdges]
  | case3 x xs y ys h ih =>
    rw [mergeEdges, List.merge.eq_def]
    simp [h, ih.1]
    simp only [List.length_cons] at ih
    omega
  | case4 x xs y ys h ih =>
    rw [mergeEdges, List.merge.eq_def]
    simp [h, ih.1]
    simp only [List.length_cons] at ih
    omega

/-- With a budget of k levels, every input of length at most 2^k reaches
singleton leaves. Empty and singleton runs incur no comparisons. -/
def sortLevels : Nat → List E → List E × Nat
  | 0, xs => (xs, 0)
  | _ + 1, [] => ([], 0)
  | _ + 1, [x] => ([x], 0)
  | k + 1, x :: y :: xs =>
    let es := x :: y :: xs
    let mid := (es.length + 1) / 2
    let left := sortLevels k (es.take mid)
    let right := sortLevels k (es.drop mid)
    let out := mergeEdges w left.1 right.1
    (out.1, left.2 + right.2 + out.2)

private theorem sortLevels_spec (k : Nat) (xs : List E) (h : xs.length ≤ 2 ^ k) :
    (sortLevels w k xs).1 = xs.mergeSort (fun x y => w x ≤ w y) ∧
    (sortLevels w k xs).2 ≤ xs.length * k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sortLevels]
    | cons x xs =>
      have he : xs = [] := by simpa using h
      simp [he, sortLevels]
  | succ k ih =>
    match xs with
    | [] => simp [sortLevels]
    | [x] => simp [sortLevels]
    | x :: y :: t =>
      let es := x :: y :: t
      let mid := (es.length + 1) / 2
      let l := es.take mid
      let r := es.drop mid
      rw [pow_succ] at h
      have hl : l.length ≤ 2 ^ k := by
        simp only [l, mid, List.length_take, es] at *
        omega
      have hr : r.length ≤ 2 ^ k := by
        simp only [r, mid, List.length_drop, es] at *
        omega
      have hsum : l.length + r.length = es.length := by
        rw [← List.length_append, List.take_append_drop]
      obtain ⟨el, bl⟩ := ih l hl
      obtain ⟨er, br⟩ := ih r hr
      obtain ⟨em, bm⟩ := mergeEdges_spec w (sortLevels w k l).1 (sortLevels w k r).1
      constructor
      · rw [sortLevels, List.mergeSort.eq_def]
        dsimp only
        rw [em, el, er]
        simp [l, r, mid, es]
      · rw [el, er, List.length_mergeSort, List.length_mergeSort, hsum] at bm
        rw [← el, ← er] at bm
        have b := Nat.add_le_add bl br
        rw [← Nat.add_mul, hsum] at b
        rw [Nat.mul_succ]
        exact Nat.add_le_add b bm

/-- Sort the given edge IDs by weight and return the measured comparisons. -/
def sortEdges (xs : List E) := sortLevels w (xs.length.log2 + 1) xs

theorem sortEdges_spec (xs : List E) :
    (sortEdges w xs).1.Perm xs ∧ WeightSorted w (sortEdges w xs).1 ∧
    (sortEdges w xs).2 ≤ comparisonSortWork xs.length := by
  have h : xs.length ≤ 2 ^ (xs.length.log2 + 1) := by
    by_cases h : xs.length = 0
    · simp [h]
    exact ((Nat.log2_lt h).mp (Nat.lt_succ_self _)).le
  obtain ⟨he, hb⟩ := sortLevels_spec w _ _ h
  unfold sortEdges
  rw [he]
  refine ⟨List.mergeSort_perm _ _, ?_, hb⟩
  have hs : (xs.mergeSort fun x y => w x ≤ w y).Pairwise (fun x y => w x ≤ w y) := by
    apply (List.pairwise_mergeSort _ _ _).imp
    · simp
    · intro x y z
      simp only [decide_eq_true_eq]
      exact le_trans
    · intro x y
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  generalize xs.mergeSort _ = es at hs ⊢
  induction es with
  | nil => trivial
  | cons e es ih =>
    rw [List.pairwise_cons] at hs
    exact ⟨hs.1, ih hs.2⟩

variable {n : Nat} [DecidableEq E]

/-- A mathematical oracle for the scan proof. The implementation uses the
union-find machine. -/
private noncomputable def exactOracle (G : Graph (Fin n) E) : ComponentOracle G := by
  classical
  refine ⟨fun A u => Finset.univ.filter (G.ConnectedIn A u), ?_, ?_, ?_⟩
  · intro A u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Graph.connected_refl _ _ _⟩
  · intro A u e he hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Graph.connected_trans
      (Finset.mem_filter.mp hu).2 (Graph.connected_of_mem_edge he)⟩
  · intro A u e he hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Graph.connected_trans
      (Finset.mem_filter.mp hu).2 (Graph.connected_symm (Graph.connected_of_mem_edge he))⟩

/-- Exchange only against edges of the competing tree. This avoids assuming
that every identifier in the ambient type denotes a graph edge. -/
private theorem exchange (G : FiniteGraph (Fin n) E) (C : ComponentOracle G.toGraph)
    (hex : ExactComponentOracle G.toGraph C) (xs ys : List E)
    (hs : WeightSorted w (xs ++ ys)) (hen : ∀ e, e ∈ xs ++ ys ↔ e ∈ G.edges)
    (T : Finset E) (ht : G.IsSpanningTree T)
    (hp : kruskal (acceptByComponent G.toGraph C) xs ∅ ⊆ T) :
    ∃ U, G.IsSpanningTree U ∧
      kruskal (acceptByComponent G.toGraph C) (xs ++ ys) ∅ ⊆ U ∧
      weight w U ≤ weight w T := by
  induction ys generalizing xs T with
  | nil => exact ⟨T, ht, by simpa using hp, le_rfl⟩
  | cons e ys ih =>
    let accept := acceptByComponent G.toGraph C
    let A := kruskal accept xs ∅
    have next : ∃ U, G.IsSpanningTree U ∧
        kruskal accept (xs ++ [e]) ∅ ⊆ U ∧ weight w U ≤ weight w T := by
      rw [kruskal_append]
      change ∃ U, G.IsSpanningTree U ∧ (if accept A e then insert e A else A) ⊆ U ∧ _
      by_cases ha : accept A e = true
      · rw [if_pos ha]
        by_cases he : e ∈ T
        · exact ⟨T, ht, Finset.insert_subset he hp, le_rfl⟩
        let S := C.component A (G.src e)
        have heG := (hen e).mp (by simp)
        have hc : G.toGraph.Crosses S e :=
          Or.inl ⟨C.mem_self _ _, by simpa [accept, acceptByComponent, S] using ha⟩
        obtain ⟨f, hf, hc', path⟩ :=
          G.exists_crossing_exchangePath_of_spanningTree ht heG hc
        obtain ⟨_, _, htree, hsub⟩ :=
          G.cut_exchange_certificate ht hp (C.respects A (G.src e)) heG hf hc' path
        have hnot := fun h => processed_prefix_excludes_of_exact_component_kruskal
          C hex xs ∅ (G.src e) f h hc'
        have hmem : f ∈ e :: ys :=
          (List.mem_append.mp ((hen f).mpr (ht.1 hf))).resolve_left hnot
        have hw : w e ≤ w f := by
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact le_rfl
          exact (weightSorted_suffix_of_append w xs _ hs).1 f hm
        refine ⟨_, htree, Finset.insert_subset (Finset.mem_insert_self _ _) hsub, ?_⟩
        have hne : e ∉ T.erase f := fun h => he (Finset.mem_of_mem_erase h)
        unfold weight
        rw [Finset.sum_insert hne]
        exact (Nat.add_le_add_right hw _).trans_eq (Finset.add_sum_erase T w hf)
      · rw [if_neg ha]
        exact ⟨T, ht, hp, le_rfl⟩
    obtain ⟨U, hu, hsub, hw⟩ := next
    obtain ⟨W, hW, hd, hb⟩ := ih (xs ++ [e]) (by simpa using hs)
      (by simpa using hen) U hu hsub
    exact ⟨W, hW, by simpa using hd, hb.trans hw⟩

/-- The measured result separates comparisons, visits, and union-find work. -/
structure Result (n : Nat) (E : Type) where
  state : State n E
  comparisons : Nat
  visits : Nat

def Result.work (r : Result n E) : Nat := r.comparisons + r.visits + r.state.cost

/-- The input can be in any order, including ties and self-loops. -/
def runUnsorted (G : Graph (Fin n) E) (edges : List E) : Result n E :=
  let sorted := sortEdges w edges
  ⟨scan G sorted.1 (initial n E), sorted.2, sorted.1.length⟩

/-- On connected inputs, enumeration of the graph edges is sufficient.
No oracle or initial optimum tree is required from the caller. -/
theorem runUnsorted_mst (G : FiniteGraph (Fin n) E) (edges : List E)
    (hen : ∀ e, e ∈ edges ↔ e ∈ G.edges) (hc : G.Spans G.edges) :
    G.IsMinimumSpanningTree w (runUnsorted w G.toGraph edges).state.selected := by
  let C := exactOracle G.toGraph
  have hex : ExactComponentOracle G.toGraph C := by
    intro A u v
    simp [C, exactOracle]
  have heq : connectivityAccept G.toGraph = acceptByComponent G.toGraph C := by
    funext A e
    classical
    simp [connectivityAccept, acceptByComponent, hex A (G.src e) (G.dst e)]
  change G.IsMinimumSpanningTree w (scan G.toGraph (sortEdges w edges).1 (initial n E)).selected
  rw [scan_initial_selected_eq_kruskal, heq]
  obtain ⟨hp, hs, _⟩ := sortEdges_spec w edges
  have hall (e) := (hp.mem_iff (a := e)).trans (hen e)
  have ht := G.kruskal_spanning_tree_of_complete_exact_component C hex _
    (Finset.empty_subset _) (fun e => (hall e).mp) (fun e => (hall e).mpr) hc G.isForest_empty
  refine ⟨ht, ?_⟩
  intro T hT
  obtain ⟨U, hu, hsub, hw⟩ := exchange w G C hex [] _ hs hall T hT (Finset.empty_subset _)
  rwa [G.spanning_tree_maximal ht hu hsub] at hw

/-- End-to-end controller work under the Chapter 19 cost model. -/
theorem runUnsorted_work (G : Graph (Fin n) E) (edges : List E) :
    (runUnsorted w G edges).work ≤ comparisonSortWork edges.length + edges.length +
      18 * (edges.length + n) * Chapter21.Analysis.inverseAckermann n := by
  obtain ⟨hp, _, hb⟩ := sortEdges_spec w edges
  have hscan := scan_initial_cost_le_inverseAckermann G (sortEdges w edges).1
  rw [hp.length_eq] at hscan
  exact Nat.add_le_add (Nat.add_le_add hb hp.length_eq.le) hscan

end CLRS.MST.StatefulKruskal
