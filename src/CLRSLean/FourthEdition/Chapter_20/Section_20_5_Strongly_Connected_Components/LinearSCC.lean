import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components.LinearDFS

/-!
# Section 20.5 — Kosaraju's algorithm with finish stacks

The first pass emits vertices in reverse finish order. In the second pass
each white root starts a fresh finish stack, whose elements form one SCC.
Neither a sort between passes nor a vertex-set scan per component is needed.
The transpose is supplied separately so its construction can be charged
independently of both traversals.
-/

namespace CLRS.Chapter22.Graph

variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Collect DFS trees in reverse order, charging one root inspection even
when the root is skipped. Each new tree already carries its own members. -/
noncomputable def collectFinishTrees (fuel : Nat) :
    List V → DFSState V → List (Finset V) → List (Finset V) × Nat
  | [], _, acc => (acc, 0)
  | u :: us, s, acc =>
    if s.color u = Color.white then
      let tree := G.finishTreeWithCost fuel u s
      let rest := collectFinishTrees fuel us tree.2.1 (tree.1 :: acc)
      (rest.1, 1 + tree.2.2 + rest.2)
    else
      let rest := collectFinishTrees fuel us s acc
      (rest.1, 1 + rest.2)

/-- One traversal refines the original component collector and the DFS
controller. The root loop contributes one additional unit per list entry. -/
theorem collectFinishTrees_spec (fuel : Nat) (vs : List V) (s : DFSState V)
    (acc : List (Finset V)) (hvs : ∀ v ∈ vs, v ∈ G.vertices) :
    (G.collectFinishTrees fuel vs s acc).1 = (G.dfsFromListCollect fuel vs s acc).1 ∧
    (G.collectFinishTrees fuel vs s acc).2 = vs.length + (G.dfsFromListWithCost fuel vs s).2 := by
  induction vs generalizing s acc with
  | nil => simp [collectFinishTrees, dfsFromListCollect, dfsFromListWithCost]
  | cons u us ih =>
    have tail : ∀ v ∈ us, v ∈ G.vertices := fun v hv => hvs v (List.mem_cons_of_mem u hv)
    by_cases hw : s.color u = Color.white
    · obtain ⟨members, erase⟩ := G.finishTreeWithCost_spec fuel u s (hvs u (by simp))
      have step := ih (G.dfsVisit fuel u s) ((G.finishTreeWithCost fuel u s).1 :: acc) tail
      rw [members] at step
      simp only [collectFinishTrees, dfsFromListCollect, dfsFromListWithCost, if_pos hw,
        erase, dfsVisitWithCost_result, step.1, step.2, members, true_and, List.length_cons]
      omega
    · have step := ih s acc tail
      simp only [collectFinishTrees, dfsFromListCollect, dfsFromListWithCost, if_neg hw,
        step.1, step.2, true_and, List.length_cons]
      omega

/-- Every ordering of the graph vertices gives the same total work for
a complete second pass, regardless of the number or sizes of the trees. -/
theorem collectFinishTrees_cost_eq (vs : List V) (hvs : vs.Perm G.vertices.toList) :
    (G.collectFinishTrees (G.vertices.card + 1) vs dfsInit []).2 =
      2 * G.vertices.card + G.edgeCount := by
  have sub : ∀ v ∈ vs, v ∈ G.vertices :=
    fun _ hv => Finset.mem_toList.mp (hvs.mem_iff.mp hv)
  let run := G.dfsFromListWithCost (G.vertices.card + 1) vs dfsInit
  have black (v : V) (hv : v ∈ G.vertices) : run.1.color v = Color.black := by
    dsimp only [run]
    rw [dfsFromListWithCost_result]
    exact (G.dfsFromList_all_black dfsInit (fun _ => .inl rfl) (Nat.succ_pos _) vs).1 v
      (hvs.mem_iff.mpr (Finset.mem_toList.mpr hv))
  have noWhite : G.whiteCount run.1 = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro v hv
    simp [black v hv]
  have edges : G.blackWeight run.1 = G.edgeCount := by
    unfold blackWeight edgeCount
    rw [Finset.filter_true_of_mem black]
  have bal : run.2 + G.whiteCount run.1 + G.blackWeight dfsInit =
      G.whiteCount dfsInit + G.blackWeight run.1 :=
    G.dfsFromListWithCost_balance sub
  rw [noWhite, edges] at bal
  simp [whiteCount, blackWeight, dfsInit] at bal
  rw [(G.collectFinishTrees_spec _ vs dfsInit [] sub).2, hvs.length_eq, Finset.length_toList]
  change G.vertices.card + run.2 = _
  omega

/-- Two DFS passes with an explicit second graph, normally the transpose. -/
noncomputable def kosarajuPasses (H : Graph V) : List (Finset V) × Nat :=
  let first := G.finishOrderWithCost
  let second := H.collectFinishTrees (H.vertices.card + 1) first.1 dfsInit []
  (second.1, first.2 + second.2)

/-- Both passes charge exactly two units per vertex and one per scanned
edge of their respective graphs. -/
theorem kosarajuPasses_cost_eq :
    (G.kosarajuPasses G.transpose).2 =
      4 * G.vertices.card + G.edgeCount + G.transpose.edgeCount := by
  obtain ⟨perm, _, first⟩ := G.finishOrderWithCost_spec
  have second := G.transpose.collectFinishTrees_cost_eq G.finishOrderWithCost.1 perm
  rw [transpose_vertices] at second
  simp only [kosarajuPasses, second, first, transpose_vertices]
  omega

/-- Given the transpose, the two finish-stack passes return an SCC partition
of the original graph. -/
theorem kosarajuPasses_isSCCPartition :
    G.IsSCCPartition (G.kosarajuPasses G.transpose).1 := by
  obtain ⟨perm, ordered, _⟩ := G.finishOrderWithCost_spec
  let vs := G.finishOrderWithCost.1
  let fuel := G.vertices.card + 1
  have sub : ∀ v ∈ vs, v ∈ G.transpose.vertices :=
    fun _ hv => Finset.mem_toList.mp (perm.mem_iff.mp hv)
  have contains : ∀ v ∈ G.vertices, v ∈ vs :=
    fun _ hv => perm.mem_iff.mpr (Finset.mem_toList.mpr hv)
  have init : G.KosarajuSCCInvariant vs dfsInit [] := by
    constructor
    · simp
    · exact fun v hv _ => contains v hv
    · exact fun _ _ => .inl (fun _ _ => rfl)
    · exact fun _ => .inl rfl
  let result := G.transpose.dfsFromListCollect fuel vs dfsInit []
  have scc : ∀ C ∈ result.1, G.IsSCC (C : Set V) :=
    G.dfsFromListCollect_kosaraju_sccs (fuel := fuel) rfl vs dfsInit []
      (ordered.imp fun h => h.le) sub init
  have inv := G.transpose.dfsFromListCollect_invariant (fuel := fuel) (Nat.succ_pos _)
    sub dfsInit [] G.transpose.collectInvariant_init
  have black : ∀ v ∈ G.vertices, result.2.color v = Color.black :=
    dfsFromListCollect_all_black (G := G.transpose) (fuel := fuel) (acc := [])
      (s0 := dfsInit) (vs := vs) (fun _ => .inl rfl) (Nat.succ_pos _) contains
  change G.IsSCCPartition (G.transpose.collectFinishTrees fuel vs dfsInit []).1
  rw [(G.transpose.collectFinishTrees_spec _ vs dfsInit [] sub).1]
  refine ⟨inv.subset, inv.nonempty, fun C hC => IsSCC.stronglyConnected G (scc C hC), ?_, ?_⟩
  · intro C hC w hw hconn
    obtain ⟨hwv, hnot⟩ := Finset.mem_sdiff.mp hw
    exact hnot (IsSCC.maximal G (scc C hC) w hwv hconn)
  · intro v hv
    obtain ⟨C, hC, hvC⟩ := inv.cover v hv (black v hv)
    exact ⟨C, ⟨hC, hvC⟩, fun _ hD =>
      unique_mem_of_pairwise_disjoint_cover inv.pairwise hD.1 hC ⟨v, hD.2, hvC⟩⟩

end CLRS.Chapter22.Graph
