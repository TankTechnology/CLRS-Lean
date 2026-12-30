import CLRSLean.Experiments.Graph.Base

/-!
# Integer Dijkstra with distance snapshots

One pass materializes a full row of labels. Its counter charges one target
probe per entry in each such row, including the source row. The scan for a
minimum and the list searches within a probe are outside this unit.
-/

namespace CLRS.Experiments.Graph

open CLRS.Chapter24 WeightedGraph
attribute [-instance] Int.instConditionallyCompleteLinearOrder

variable {n : Nat}

namespace Dijkstra

structure State (n : Nat) where
  pending : List (Fin n)
  result : Run n

noncomputable def view (st : State n) : DijkstraState (Fin n) :=
  ⟨Finset.univ \ st.pending.toFinset, value st.result.row⟩

@[simp] theorem pending (st : State n) (v : Fin n) :
    v ∈ (view st).S ↔ v ∉ st.pending := by simp [view]

def start (g : Network (Fin n)) (s : Fin n) : State n :=
  let r := cache (List.finRange n) fun v =>
    if v = s then ⟨0,[s]⟩ else if (s,v) ∈ g.edges then ⟨↑(g.weight s v),[s,v]⟩ else ⟨⊤,[]⟩
  ⟨(List.finRange n).erase s, ⟨r, [snapshot r], [s.val], n⟩⟩

def settle (g : Network (Fin n)) (st : State n) (u : Fin n) : State n :=
  let r := st.result.row
  let next := cache (List.finRange n) fun v =>
    if (u,v) ∈ g.edges then improve (r v) (r u) (g.weight u v) v else r v
  ⟨st.pending.erase u, ⟨next, st.result.frames ++ [snapshot next],
    st.result.order ++ [u.val], st.result.work + n⟩⟩

theorem start_view (g : Network (Fin n)) (s : Fin n) :
    view (start g s) = g.model.dijkstraInit s := by
  ext v
  · simp [start, (List.nodup_finRange n).mem_erase_iff, dijkstraInit]
  · simp only [view, start, value, cache_get _ _ _ (List.mem_finRange _),
      dijkstraInit, Network.edge]
    split
    · simp
    · split <;> rfl

theorem settle_view (g : Network (Fin n)) (st : State n) (hn : st.pending.Nodup) (u : Fin n) :
    view (settle g st u) = g.model.dijkstraSettle (view st) u := by
  ext v
  · simp [settle, hn.mem_erase_iff, dijkstraSettle, or_iff_not_imp_left]
  · simp only [view, settle, value, cache_get _ _ _ (List.mem_finRange _),
      dijkstraSettle, Network.edge]
    split
    · exact improve_cost _ _ _ _
    · rfl

def loop (g : Network (Fin n)) : Nat → State n → State n
  | 0, st => st
  | k+1, st =>
    match st.pending.argmin (fun v => (st.result.row v).cost) with
    | none => st
    | some u => loop g k (settle g st u)

theorem loop_correct (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg)
    (δ : Fin n → WithTop ℝ) (hδ : ∀ v, g.model.IsShortestDist s v (δ v))
    (k : Nat) (st : State n) (hn : st.pending.Nodup) (hk : st.pending.length ≤ k)
    (hi : g.model.DijkstraInvariant hnn s δ hδ (view st)) :
    ∀ v, value (loop g k st).result.row v = δ v := by
  induction k generalizing st with
  | zero =>
    intro v
    exact hi.hsettled v ((pending st v).mpr (by simp [List.eq_nil_of_length_eq_zero (by omega : st.pending.length = 0)]))
  | succ k ih =>
    rw [loop]
    split
    · next he =>
      intro v
      exact hi.hsettled v ((pending st v).mpr (by simp [List.argmin_eq_none.mp he]))
    · next u he =>
      have hu := List.argmin_mem he
      apply ih _ (hn.erase u)
      · simp only [settle, List.length_erase_of_mem hu]
        omega
      rw [settle_view g st hn]
      apply g.model.dijkstraSettle_invariant hnn s δ hδ _ hi
      · simp [hu]
      · intro v hv
        simp only [pending, not_not] at hv
        exact embed_le.mpr (List.le_of_mem_argmin (f := fun v => (st.result.row v).cost) hv he)

theorem loop_count (g : Network (Fin n)) (k : Nat) (st : State n)
    (hk : st.pending.length ≤ k) :
    (loop g k st).result.work = st.result.work + st.pending.length * n ∧
    (loop g k st).result.order.length = st.result.order.length + st.pending.length ∧
    (loop g k st).result.frames.length = st.result.frames.length + st.pending.length := by
  induction k generalizing st with
  | zero => simp [loop, Nat.eq_zero_of_le_zero hk]
  | succ k ih =>
    rw [loop]
    split
    · next he => simp [List.argmin_eq_none.mp he]
    · next u he =>
      have hu := List.argmin_mem he
      have hlen := List.length_erase_of_mem hu
      have hp := List.length_pos_of_mem hu
      have h : (settle g st u).pending.length ≤ k := by
        change (st.pending.erase u).length ≤ k
        omega
      have hsplit : (st.pending.erase u).length * n + n = st.pending.length * n := by
        rw [← Nat.succ_mul, show (st.pending.erase u).length.succ = st.pending.length by omega]
      obtain ⟨hw,ho,hf⟩ := ih _ h
      rw [hw,ho,hf]
      simp only [settle, List.length_append, List.length_singleton]
      omega

end Dijkstra

open Dijkstra

def dijkstraRun (g : Network (Fin n)) (s : Fin n) : Run n :=
  (loop g n (start g s)).result

/-- Exact refinement for every nonnegative integer graph, including ties
and unreachable vertices. No caller-supplied adjacency proof is needed. -/
theorem dijkstraRun_correct (g : Network (Fin n)) (s v : Fin n) (hnn : g.model.Nonneg) :
    g.model.IsShortestDist s v (value (dijkstraRun g s).row v) := by
  have hδ := g.model.relaxDist_isShortestDist (g.model.noNegCycle_of_nonneg hnn) s
  have hinv := g.model.dijkstraInit_invariant hnn s _ hδ
  rw [← start_view g s] at hinv
  have hlen : (start g s).pending.length ≤ n := by
    simp [start, List.length_erase_of_mem (List.mem_finRange s)]
  have he := loop_correct g s hnn _ hδ n (start g s) ((List.nodup_finRange n).erase s) hlen hinv v
  unfold dijkstraRun
  rw [he]
  exact hδ v

theorem dijkstraRun_count (g : Network (Fin n)) (s : Fin n) :
    (dijkstraRun g s).work = n * n ∧
    (dijkstraRun g s).order.length = n ∧ (dijkstraRun g s).frames.length = n := by
  have hl : (start g s).pending.length = n-1 := by
    simp [start, List.length_erase_of_mem (List.mem_finRange s)]
  obtain ⟨hw,ho,hf⟩ := loop_count g n (start g s) (by omega)
  have hp := s.isLt
  have h : (n-1)*n + n = n*n := by rw [← Nat.succ_mul, show (n-1).succ = n by omega]
  unfold dijkstraRun
  rw [hw,ho,hf,hl]
  simp only [start, List.length_singleton]
  omega

def dijkstra (n source : Nat) (edges : List Edge) : Option (Run n) := do
  let g ← parse n edges
  if h : source < n then
    if g.nonnegative then return dijkstraRun g ⟨source,h⟩ else none
  else none

theorem dijkstra_correct {source : Nat} {es : List Edge} {r : Run n}
    (ok : dijkstra n source es = some r) :
    ∃ (g : Network (Fin n)) (hs : source < n), parse n es = some g ∧ g.model.Nonneg ∧
      r.work = n * n ∧ ∀ v, g.model.IsShortestDist ⟨source,hs⟩ v (value r.row v) := by
  unfold dijkstra at ok
  cases hp : parse n es with
  | none => simp [hp] at ok
  | some g =>
    simp only [hp, Option.bind_eq_bind, Option.bind, Option.pure_def] at ok
    split at ok
    · next hs =>
      split at ok
      · next hn =>
        cases ok
        have h := g.nonnegative_iff.mp hn
        exact ⟨g,hs,rfl,h,(dijkstraRun_count _ _).1,fun v => dijkstraRun_correct _ _ _ h⟩
      · contradiction
    · contradiction


theorem dijkstra_count {source : Nat} {es : List Edge} {r : Run n}
    (ok : dijkstra n source es = some r) : r.work = n*n := by
  obtain ⟨_,_,_,_,hw,_⟩ := dijkstra_correct ok
  exact hw

end CLRS.Experiments.Graph
