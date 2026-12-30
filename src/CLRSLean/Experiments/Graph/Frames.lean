import CLRSLean.Experiments.Graph.Johnson

/-!
# What the graph snapshots mean

Each Bellman–Ford frame is the exact result of the chapter recurrence at
its own round. This includes the super-source phase of Johnson's algorithm.
Every Dijkstra frame satisfies the chapter invariant with the settled set
reconstructed from the recorded prefix of the settlement order.
-/

namespace CLRS.Experiments.Graph

open CLRS.Chapter24 WeightedGraph
attribute [-instance] Int.instConditionallyCompleteLinearOrder

variable {n : Nat}

/-- Embedding all the integer frames recovers the entire chain of reference
vectors, including round zero and the last row before the cycle test. -/
theorem BF.frames_refine {V : Type} [Fintype V] [DecidableEq V] (g : Network V)
    (vs : List V) (hall : ∀ v, v ∈ vs) (s : V) (k : Nat) :
    (rounds g vs s k).frames.map (fun frame => frame.map embed) =
      (List.range (k+1)).map (fun i => vs.map (g.model.relaxDist s i)) := by
  have hv (j : Nat) :
      ((vs.map fun v => (show Option Int from ((rounds g vs s j).row v).cost)).map embed) =
        vs.map (g.model.relaxDist s j) := by
    change (vs.map fun v => ((rounds g vs s j).row v).cost).map embed = _
    rw [List.map_map, ← rounds_value g vs hall]
    rfl
  induction k with
  | zero => exact congrArg (fun row => [row]) (hv 0)
  | succ k ih =>
    have next : (rounds g vs s (k+1)).frames =
        (rounds g vs s k).frames ++ [vs.map fun v =>
          (show Option Int from ((rounds g vs s (k+1)).row v).cost)] := rfl
    rw [next, List.map_append, ih, List.range_succ (n := k+1), List.map_append]
    exact congrArg (fun row => _ ++ [row]) (hv (k+1))

namespace Dijkstra

/-- At frame index i, read the first i + 1 settlements to reconstruct
the abstract settled set. -/
noncomputable def frameView (order : List Nat) (i : Nat) (frame : List (Option Int)) :
    DijkstraState (Fin n) where
  S := Finset.univ.filter fun v => v.val ∈ order.take (i+1)
  d := fun v => embed (frame[v.val]?.getD none)

structure History (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg)
    (δ : Fin n → WithTop ℝ) (hδ : ∀ v, g.model.IsShortestDist s v (δ v)) (st : State n) : Prop where
  settled : ∀ v, v.val ∈ st.result.order ↔ v ∈ (view st).S
  distinct : st.result.order.Nodup
  lengths : st.result.frames.length = st.result.order.length
  snapshots : ∀ i frame, st.result.frames[i]? = some frame →
    g.model.DijkstraInvariant hnn s δ hδ (frameView st.result.order i frame)

theorem frame_eq (st : State n)
    (hm : ∀ v : Fin n, v.val ∈ st.result.order ↔ v ∈ (view st).S)
    (i : Nat) (hi : st.result.order.length ≤ i+1) :
    frameView st.result.order i (snapshot st.result.row) = view st := by
  ext v
  · simp only [frameView, Finset.mem_filter, Finset.mem_univ, true_and, List.take_of_length_le hi]
    exact hm v
  · simp [frameView,snapshot,view,value]

theorem start_history (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg)
    (δ : Fin n → WithTop ℝ) (hδ : ∀ v, g.model.IsShortestDist s v (δ v)) :
    History g s hnn δ hδ (start g s) := by
  have hm (v : Fin n) : v.val ∈ (start g s).result.order ↔ v ∈ (view (start g s)).S := by
    rw [start_view]
    simp [start,dijkstraInit, Fin.val_inj]
  refine ⟨hm,by simp [start],rfl,?_⟩
  rintro (_ | i) frame hf
  · have h : frame = snapshot (start g s).result.row := (Option.some.inj hf).symm
    rw [h,frame_eq _ hm _ (by simp [start]),start_view]
    exact g.model.dijkstraInit_invariant hnn s δ hδ
  · simp [start] at hf

theorem next_history (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg)
    (δ : Fin n → WithTop ℝ) (hδ : ∀ v, g.model.IsShortestDist s v (δ v))
    (st : State n) (hn : st.pending.Nodup) (history : History g s hnn δ hδ st)
    (u : Fin n) (hu : u ∉ (view st).S)
    (hi : g.model.DijkstraInvariant hnn s δ hδ (view (settle g st u))) :
    History g s hnn δ hδ (settle g st u) := by
  have hm (v : Fin n) : v.val ∈ (settle g st u).result.order ↔
      v ∈ (view (settle g st u)).S := by
    rw [settle_view g st hn]
    simp only [settle, List.mem_append, List.mem_singleton, history.settled,
      Fin.val_inj, dijkstraSettle, Finset.mem_insert, or_comm]
  refine ⟨hm,history.distinct.append (by simp) (List.disjoint_singleton.mpr
    (fun h => hu ((history.settled u).mp h))),by simp [settle,history.lengths],?_⟩
  intro i frame hf
  change (st.result.frames ++ [snapshot (settle g st u).result.row])[i]? = some frame at hf
  by_cases h : i < st.result.frames.length
  · rw [List.getElem?_append_left h] at hf
    have eq : frameView (n := n) (settle g st u).result.order i frame =
        frameView st.result.order i frame := by
      have le : i+1 ≤ st.result.order.length := by rw [← history.lengths]; omega
      simp only [frameView,settle,List.take_append_of_le_length le]
    rw [eq]
    exact history.snapshots i frame hf
  · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hf
    split at hf
    · cases hf
      rw [frame_eq _ hm _ (by simp [settle,← history.lengths]; omega)]
      exact hi
    · contradiction

theorem loop_history (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg)
    (δ : Fin n → WithTop ℝ) (hδ : ∀ v, g.model.IsShortestDist s v (δ v))
    (k : Nat) (st : State n) (hn : st.pending.Nodup)
    (hi : g.model.DijkstraInvariant hnn s δ hδ (view st))
    (hist : History g s hnn δ hδ st) :
    History g s hnn δ hδ (loop g k st) := by
  induction k generalizing st with
  | zero => exact hist
  | succ k ih =>
    rw [loop]
    split
    · exact hist
    · next u he =>
      have hu : u ∉ (view st).S := by simp [List.argmin_mem he]
      have hm : ∀ y, y ∉ (view st).S → (view st).d u ≤ (view st).d y := by
        intro y hy
        simp only [pending,not_not] at hy
        exact embed_le.mpr (List.le_of_mem_argmin (f := fun v => (st.result.row v).cost) hy he)
      have hi' := g.model.dijkstraSettle_invariant hnn s δ hδ _ hi u hu hm
      rw [← settle_view g st hn] at hi'
      exact ih _ (hn.erase u) hi' (next_history _ _ _ _ _ _ hn hist u hu hi')

end Dijkstra
open Dijkstra

/-- All settled cells are exact, tentative labels do not underestimate,
and the frontier inequalities hold in each recorded snapshot. -/
theorem dijkstraRun_frames (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg)
    (δ : Fin n → WithTop ℝ) (hδ : ∀ v, g.model.IsShortestDist s v (δ v)) :
    (dijkstraRun g s).order.Nodup ∧
    ∀ i frame, (dijkstraRun g s).frames[i]? = some frame →
      g.model.DijkstraInvariant hnn s δ hδ (frameView (dijkstraRun g s).order i frame) := by
  have hi := g.model.dijkstraInit_invariant hnn s δ hδ
  rw [← start_view g s] at hi
  have h := loop_history g s hnn δ hδ n _ ((List.nodup_finRange n).erase s) hi
    (start_history g s hnn δ hδ)
  exact ⟨h.distinct,h.snapshots⟩

end CLRS.Experiments.Graph
