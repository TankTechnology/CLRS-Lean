import CLRSLean.FourthEdition.Chapter_20.Section_20_5_Strongly_Connected_Components
import CLRSLean.FourthEdition.Chapter_20.Section_20_3_DFS.Cost

/-!
# Section 20.5 — Recording DFS finish events

The first pass of Kosaraju's algorithm pushes each vertex when it turns black.
This gives decreasing finish times directly. In the second pass the same
operation starts with an empty stack for every tree. Its stack contains
exactly the newly black vertices, with a proof of distinctness, so it can
be used directly as a finite set.

As in Section 20.3, the graph provides abstract adjacency lists and the state
has abstract field access. We count one unit for each root tested, one for
each finish event (including its stack push) and one per scanned edge.
-/

namespace CLRS.Chapter22.Graph

variable {V : Type} [DecidableEq V] (G : Graph V)

namespace FinishDFS

/-- State, reverse finish order, and work performed during a visit. -/
structure Run (V : Type) [DecidableEq V] where
  state : DFSState V
  stack : List V
  work : Nat

/-- Erase the output stack while keeping the controller counter. -/
def Run.erase (r : Run V) : DFSState V × Nat := (r.state, r.work)

/-- The adjacency fold threads a single stack through all recursive calls. -/
noncomputable def visit : Nat → V → DFSState V → List V → Run V
  | 0, _, s, stack => ⟨s, stack, 0⟩
  | n + 1, u, s, stack =>
    if s.color u = Color.white then
      let start := (s.setColor u Color.gray).setDiscovery u
      let r := (G.adj u).toList.foldl (fun (a : Run V) v =>
        if a.state.color v = Color.white then
          let child := visit n v (a.state.setParent v u) a.stack
          { child with work := a.work + child.work }
        else a) ⟨start, stack, 0⟩
      ⟨(r.state.setColor u Color.black).setFinish u, u :: r.stack, 1 + (G.adj u).card + r.work⟩
    else ⟨s, stack, 0⟩

/-- Erasure recovers both the state and the actual cost of the original visit. -/
theorem visit_erase (fuel : Nat) (u : V) (s : DFSState V) (stack : List V) :
    (visit G fuel u s stack).erase = dfsVisitWithCost G fuel u s := by
  induction fuel generalizing u s stack with
  | zero => rfl
  | succ n ih =>
    by_cases hw : s.color u = Color.white
    · let step := fun (a : Run V) v =>
        if a.state.color v = Color.white then
          let child := visit G n v (a.state.setParent v u) a.stack
          { child with work := a.work + child.work }
        else a
      let old := fun (a : DFSState V × Nat) v =>
        if a.1.color v = Color.white then
          let c := dfsVisitWithCost G n v (a.1.setParent v u)
          (c.1, a.2 + c.2)
        else a
      have hstep : ∀ a v, old (Run.erase a) v = Run.erase (step a v) := by
        intro a v
        by_cases hv : a.state.color v = Color.white
        · simp [old, step, Run.erase, hv, ← ih v (a.state.setParent v u) a.stack]
        · simp [old, step, Run.erase, hv]
      let start : Run V := ⟨(s.setColor u Color.gray).setDiscovery u, stack, 0⟩
      let finish := fun (a : DFSState V × Nat) =>
        ((a.1.setColor u Color.black).setFinish u, 1 + (G.adj u).card + a.2)
      rw [visit, if_pos hw, dfsVisitWithCost, if_pos hw]
      exact congrArg finish (List.foldl_hom Run.erase (l := (G.adj u).toList)
        (init := start) hstep).symm
    · simp [visit, dfsVisitWithCost, hw, Run.erase]

/-- The marker selects vertices eligible for the current stack. This lets a
whole forest or just one tree share the same preservation proof. -/
structure Valid (mark : V → Prop) (s : DFSState V) (stack : List V) : Prop where
  white : ∀ v ∈ G.vertices, s.color v = Color.white → mark v
  mem : ∀ v, v ∈ stack ↔ mark v ∧ s.color v = Color.black
  earlier : ∀ v ∈ stack, finishTime s v < s.time
  ordered : stack.Pairwise (fun u v => finishTime s v < finishTime s u)

variable {G} {mark : V → Prop} {s : DFSState V} {stack : List V}

theorem Valid.nodup (h : Valid G mark s stack) : stack.Nodup :=
  h.ordered.imp (fun {_ _} hlt heq => by subst_vars; exact lt_irrefl _ hlt)

theorem Valid.parent (h : Valid G mark s stack) (v u : V) :
    Valid G mark (s.setParent v u) stack :=
  ⟨h.white, h.mem, h.earlier, h.ordered⟩

theorem Valid.discover (h : Valid G mark s stack) {u : V} (hw : s.color u = Color.white) :
    Valid G mark ((s.setColor u Color.gray).setDiscovery u) stack := by
  constructor
  · intro v hv hvw
    apply h.white v hv
    by_cases he : v = u <;> simp_all
  · intro v
    rw [h.mem]
    by_cases he : v = u <;> simp [he, hw]
  · intro v hv
    exact Nat.lt_succ_of_lt (h.earlier v hv)
  · exact h.ordered

theorem Valid.finish (h : Valid G mark s stack) {u : V} (hm : mark u) (hg : s.color u = Color.gray) :
    Valid G mark ((s.setColor u Color.black).setFinish u) (u :: stack) := by
  let t := (s.setColor u Color.black).setFinish u
  have fresh (v : V) (hv : v ∈ stack) : v ≠ u := by
    rintro rfl
    exact Color.noConfusion (hg.symm.trans ((h.mem v).mp hv).2)
  have same (v : V) (hv : v ∈ stack) : finishTime t v = finishTime s v := by
    simp [t, finishTime, fresh v hv]
  have now : finishTime t u = s.time := by simp [t, finishTime]
  change Valid G mark t (u :: stack)
  constructor
  · intro v hv hvw
    apply h.white v hv
    by_cases he : v = u <;> simp [t, he] at hvw ⊢
    exact hvw
  · intro v
    rw [List.mem_cons, h.mem]
    by_cases he : v = u <;> simp [t, he, hm]
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [now]
      exact Nat.lt_succ_self _
    · rw [same v hv]
      exact Nat.lt_succ_of_lt (h.earlier v hv)
  · apply List.pairwise_cons.mpr
    constructor
    · intro v hv
      rw [same v hv, now]
      exact h.earlier v hv
    · exact h.ordered.imp_of_mem (fun {a b} ha hb hlt => by
        rw [same a ha, same b hb]
        exact hlt)

variable (G)

theorem visit_state (fuel : Nat) (u : V) (s : DFSState V) (stack : List V) :
    (visit G fuel u s stack).state = dfsVisit G fuel u s :=
  (congrArg Prod.fst (visit_erase G fuel u s stack)).trans (dfsVisitWithCost_result G fuel u s)

/-- A complete recursive visit preserves the stack invariant, even when
some ancestors are still gray. -/
theorem visit_valid (fuel : Nat) (u : V) (h : Valid G mark s stack)
    (hu : s.color u = Color.white → mark u) :
    Valid G mark (visit G fuel u s stack).state (visit G fuel u s stack).stack := by
  induction fuel generalizing u s stack with
  | zero => exact h
  | succ n ih =>
    by_cases hw : s.color u = Color.white
    · let step := fun (a : Run V) v =>
        if a.state.color v = Color.white then
          let child := visit G n v (a.state.setParent v u) a.stack
          { child with work := a.work + child.work }
        else a
      let start : Run V := ⟨(s.setColor u Color.gray).setDiscovery u, stack, 0⟩
      have fold (xs : List V) (a : Run V) (ha : Valid G mark a.state a.stack)
          (hg : a.state.color u = Color.gray) (hx : ∀ v ∈ xs, v ∈ G.vertices) :
          Valid G mark (xs.foldl step a).state (xs.foldl step a).stack ∧
            (xs.foldl step a).state.color u = Color.gray := by
        induction xs generalizing a with
        | nil => exact ⟨ha, hg⟩
        | cons v vs rest =>
          have tail : ∀ w ∈ vs, w ∈ G.vertices :=
            fun w hy => hx w (List.mem_cons_of_mem v hy)
          rw [List.foldl_cons]
          by_cases hv : a.state.color v = Color.white
          · have hm := ha.white v (hx v (by simp)) hv
            have hchild := ih v (ha.parent v u) (fun _ => hm)
            have hne : u ≠ v := by
              rintro rfl
              simp [hv] at hg
            apply rest _ _ _ tail
            · simpa only [step, if_pos hv] using hchild
            · simp only [step, if_pos hv, visit_state]
              exact dfsVisit_preserves_gray G hg hne
          · simpa only [step, if_neg hv] using rest a ha hg tail
      have hf := fold (G.adj u).toList start (h.discover hw) (by simp [start])
        (fun _ hv => G.adj_mem_right (Finset.mem_toList.mp hv))
      rw [visit, if_pos hw]
      exact hf.1.finish (hu hw) hf.2
    · simpa only [visit, if_neg hw] using h

/-- Run the first pass over the root list, pushing onto a shared stack.
Every root inspection costs one unit, even when the root is already black. -/
noncomputable def forest (fuel : Nat) : List V → DFSState V → List V → Run V
  | [], s, stack => ⟨s, stack, 0⟩
  | u :: us, s, stack =>
    if s.color u = Color.white then
      let tree := visit G fuel u s stack
      let rest := forest fuel us tree.state tree.stack
      { rest with work := 1 + tree.work + rest.work }
    else
      let rest := forest fuel us s stack
      { rest with work := 1 + rest.work }

theorem forest_valid (fuel : Nat) (vs : List V) (h : Valid G mark s stack)
    (hvs : ∀ v ∈ vs, v ∈ G.vertices) :
    Valid G mark (forest G fuel vs s stack).state (forest G fuel vs s stack).stack := by
  induction vs generalizing s stack with
  | nil => exact h
  | cons u us ih =>
    have htail : ∀ v ∈ us, v ∈ G.vertices := fun v hv => hvs v (List.mem_cons_of_mem u hv)
    rw [forest]
    split
    · exact ih (visit_valid G fuel u h (h.white u (hvs u (by simp)))) htail
    · exact ih h htail

theorem forest_erase (fuel : Nat) (vs : List V) (s : DFSState V) (stack : List V) :
    (forest G fuel vs s stack).state = (dfsFromListWithCost G fuel vs s).1 ∧
    (forest G fuel vs s stack).work = vs.length + (dfsFromListWithCost G fuel vs s).2 := by
  induction vs generalizing s stack with
  | nil => simp [forest, dfsFromListWithCost]
  | cons u us ih =>
    by_cases hw : s.color u = Color.white
    · have step := ih (visit G fuel u s stack).state (visit G fuel u s stack).stack
      simp only [forest, dfsFromListWithCost, if_pos hw, ← visit_erase G fuel u s stack,
        Run.erase, List.length_cons, step.1, step.2, true_and]
      omega
    · have step := ih s stack
      simp only [forest, dfsFromListWithCost, if_neg hw, List.length_cons, step.1, step.2, true_and]
      omega

end FinishDFS

open FinishDFS

variable (G : Graph V)

/-- The first DFS pass returns its finish stack and controller work. -/
noncomputable def finishOrderWithCost : List V × Nat :=
  let r := forest G (G.vertices.card + 1) G.vertices.toList dfsInit []
  (r.stack, r.work)

/-- The finish stack is a permutation of all vertices in strictly decreasing
order of finish time. The two vertex charges account for root tests and
finish events. -/
theorem finishOrderWithCost_spec :
    G.finishOrderWithCost.1.Perm G.vertices.toList ∧
    G.finishOrderWithCost.1.Pairwise (fun u v => finishTime G.dfs v < finishTime G.dfs u) ∧
    G.finishOrderWithCost.2 = 2 * G.vertices.card + G.edgeCount := by
  have init : Valid G (fun v => v ∈ G.vertices) dfsInit [] := by
    constructor
    · exact fun _ hv _ => hv
    · simp [dfsInit]
    · simp
    · simp
  have h := forest_valid G (G.vertices.card + 1) G.vertices.toList init
    (fun _ hv => Finset.mem_toList.mp hv)
  obtain ⟨hs, hw⟩ := forest_erase G (G.vertices.card + 1) G.vertices.toList dfsInit []
  rw [hs, dfsFromListWithCost_result] at h
  change Valid G (fun v => v ∈ G.vertices) G.dfs G.finishOrderWithCost.1 at h
  refine ⟨?_, h.ordered, ?_⟩
  · apply (List.perm_ext_iff_of_nodup h.nodup (Finset.nodup_toList _)).mpr
    intro v
    rw [h.mem, Finset.mem_toList]
    exact ⟨And.left, fun hv => ⟨hv, G.dfs_all_black hv⟩⟩
  · change G.finishOrderWithCost.2 = G.vertices.toList.length + G.dfsWithCost.2 at hw
    rw [hw, Finset.length_toList, dfsWithCost_cost_eq]
    omega

/-- Run a single tree with an empty stack. The stack is duplicate-free, so
the underlying list can represent a finite set without a membership scan. -/
noncomputable def finishTreeWithCost (fuel : Nat) (u : V) (s : DFSState V) :
    Finset V × DFSState V × Nat :=
  let tree := visit G fuel u s []
  let nodup : tree.stack.Nodup := by
    have init : Valid G (fun v => s.color v = Color.white) s [] := by
      constructor
      · exact fun _ _ hw => hw
      · intro v
        simp
        intro hw
        simp [hw]
      · simp
      · simp
    exact (visit_valid G fuel u init (fun hw => hw)).nodup
  (⟨tree.stack, nodup⟩, tree.state, tree.work)

/-- A tree's finish stack contains exactly the newly black vertices. -/
theorem finishTreeWithCost_spec (fuel : Nat) (u : V) (s : DFSState V) (hu : u ∈ G.vertices) :
    (G.finishTreeWithCost fuel u s).1 =
      G.vertices.filter (fun v => s.color v = Color.white ∧ (dfsVisit G fuel u s).color v = Color.black) ∧
    (G.finishTreeWithCost fuel u s).2 = dfsVisitWithCost G fuel u s := by
  refine ⟨?_, visit_erase G fuel u s []⟩
  have init : Valid G (fun v => v ∈ G.vertices ∧ s.color v = Color.white) s [] := by
    constructor
    · exact fun _ hv hw => ⟨hv, hw⟩
    · intro v
      simp
      intro _ hw
      simp [hw]
    · simp
    · simp
  have h := visit_valid G fuel u init (fun hw => ⟨hu, hw⟩)
  ext v
  change v ∈ (visit G fuel u s []).stack ↔ _
  rw [h.mem, Finset.mem_filter, visit_state]
  exact and_assoc

end CLRS.Chapter22.Graph
