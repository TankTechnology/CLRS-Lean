import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components

/-!
# 20.5. Building the transpose one edge at a time

Visit each row once. For every edge from u to v, push u onto the incoming
list for v. Distinct outgoing neighbors and distinct rows ensure these lists
have no duplicates, so packaging them as finite sets needs no second scan.

The graph model supplies finite adjacency enumerations. One unit pays for
opening a row and one for a table update with a list push. The model treats
table access and update as primitives and excludes representation costs.
-/

namespace CLRS.Chapter22.Graph

variable {V : Type} [DecidableEq V]

private def pushIncoming (u : V) (rows : (V → List V) × Nat) (v : V) :
    (V → List V) × Nat :=
  (Function.update rows.1 v (u :: rows.1 v), rows.2 + 1)

private theorem pushIncoming_fold (u : V) (vs : List V) (rows : (V → List V) × Nat)
    (x v : V) :
    let out := vs.foldl (pushIncoming u) rows
    (out.1 v).count x = (rows.1 v).count x + (if u = x then vs.count v else 0) ∧
      out.2 = rows.2 + vs.length := by
  induction vs generalizing rows with
  | nil => simp
  | cons w vs ih =>
    specialize ih (pushIncoming u rows w)
    simp only [List.foldl_cons, List.length_cons, pushIncoming, List.count_cons,
      beq_iff_eq] at ih ⊢
    constructor
    · rw [ih.1]
      by_cases hw : w = v
      · subst w
        simp only [Function.update_self, List.count_cons, beq_iff_eq, if_true]
        split <;> omega
      · simp [Function.update_of_ne (Ne.symm hw), hw]
    · rw [ih.2]
      omega

variable (G : Graph V)

private noncomputable def reverseRows : List V → (V → List V) × Nat
  | [] => (fun _ => [], 0)
  | u :: us =>
    let rows := reverseRows us
    (G.adj u).toList.foldl (pushIncoming u) (rows.1, rows.2 + 1)

private theorem reverseRows_spec (us : List V) (x v : V) :
    let out := G.reverseRows us
    (out.1 v).count x = (if v ∈ G.adj x then us.count x else 0) ∧
      out.2 = us.length + (us.map fun u => (G.adj u).card).sum := by
  induction us with
  | nil => simp [reverseRows]
  | cons u us ih =>
    have h := pushIncoming_fold u (G.adj u).toList
      ((G.reverseRows us).1, (G.reverseRows us).2 + 1) x v
    simp only [reverseRows, List.length_cons, List.map_cons, List.sum_cons, List.count_cons,
      beq_iff_eq, Finset.length_toList, (G.adj u).nodup_toList.count,
      Finset.mem_toList] at h ⊢
    constructor
    · rw [h.1, ih.1]
      by_cases he : u = x
      · subst u
        split_ifs <;> omega
      · simp [he]
    · rw [h.2, ih.2]
      omega

private theorem incoming_count (x v : V) :
    ((G.reverseRows G.vertices.toList).1 v).count x =
      if x ∈ G.vertices ∧ v ∈ G.adj x then 1 else 0 := by
  simp only [(G.reverseRows_spec G.vertices.toList x v).1, G.vertices.nodup_toList.count,
    Finset.mem_toList]
  split_ifs <;> simp_all

private theorem incoming_nodup (v : V) :
    ((G.reverseRows G.vertices.toList).1 v).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro x
  rw [incoming_count]
  split <;> decide

private noncomputable def incoming (v : V) : Finset V :=
  ⟨(G.reverseRows G.vertices.toList).1 v, G.incoming_nodup v⟩

private theorem incoming_eq (v : V) : G.incoming v = G.transpose.adj v := by
  ext x
  change x ∈ (G.reverseRows G.vertices.toList).1 v ↔ x ∈ G.transpose.adj v
  rw [← List.count_pos_iff, incoming_count]
  split <;> simp_all [transpose]

/-- Transpose built by scattering outgoing edges to incoming lists. -/
noncomputable def transposeWithCost : Graph V × Nat :=
  let rows := G.reverseRows G.vertices.toList
  let adj := fun v => (⟨rows.1 v, G.incoming_nodup v⟩ : Finset V)
  (⟨G.vertices, adj, by
    intro v hv
    change G.incoming v ⊆ _
    rw [incoming_eq]
    exact G.transpose.adj_sub v hv, by
    intro v hv
    change G.incoming v = _
    rw [incoming_eq]
    exact G.transpose.adj_outside v hv⟩, rows.2)

/-- Erasing the counter gives exactly the graph used by the SCC specification. -/
theorem transposeWithCost_result : G.transposeWithCost.1 = G.transpose := by
  have h : G.incoming = G.transpose.adj := funext (G.incoming_eq)
  simp only [transposeWithCost]
  congr 1

/-- Row visits and edge pushes in the same run. -/
theorem transposeWithCost_cost_eq :
    G.transposeWithCost.2 = G.vertices.card + G.edgeCount := by
  by_cases h : G.vertices.Nonempty
  · obtain ⟨x, _⟩ := h
    simpa only [transposeWithCost, edgeCount, Finset.length_toList,
      ← List.sum_toFinset _ G.vertices.nodup_toList, Finset.toList_toFinset] using
      (G.reverseRows_spec G.vertices.toList x x).2
  · simp [transposeWithCost, edgeCount, Finset.not_nonempty_iff_eq_empty.mp h, reverseRows]

theorem edgeCount_transpose : G.transpose.edgeCount = G.edgeCount := by
  simp only [edgeCount, transpose, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.card_filter]
  congr 1
  ext v
  exact Finset.mem_filter.trans ⟨And.right, fun hv => ⟨G.adj_sub u hu hv, hv⟩⟩

end CLRS.Chapter22.Graph
