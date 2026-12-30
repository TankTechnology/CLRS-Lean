import CLRSLean.Experiments.Graph.Johnson

/-!
# Checking shortest-path trees independently

The checker only reads the proposed labels and the graph. The parent route
must be the exact prefix before the last edge. Hence following parents strictly
decreases route length even on graphs with zero-weight cycles.
-/

namespace CLRS.Experiments.Graph
open CLRS.Chapter24 WeightedGraph
attribute [-instance] Int.instConditionallyCompleteLinearOrder

variable {n : Nat}

/-- Each non-root label is either empty at infinity or comes from an
actual edge out of a finite label, extending its saved route by one vertex. -/
def Link (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n)) (v : Fin n) : Prop :=
  if v = s then (r v).cost = 0 ∧ (r v).route = [s]
  else ((r v).cost = ⊤ ∧ (r v).route = []) ∨
    ∃ u, (u,v) ∈ g.edges ∧ (r u).cost ≠ ⊤ ∧
      (r v).cost = (r u).cost + ↑(g.weight u v) ∧ (r v).route = (r u).route ++ [v]

instance (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n)) (v : Fin n) :
    Decidable (Link g s r v) := by unfold Link; infer_instance

def check (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n)) : Bool :=
  decide (∀ v, Link g s r v) && (BF.inspect g r g.edges).1

theorem check_iff (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n)) :
    check g s r ↔ (∀ v, Link g s r v) ∧
      ∀ u v, g.model.Adj u v → value r v ≤ value r u + ↑(g.model.w u v) := by
  simp [check, BF.inspect_iff, Adj]

def Realizes (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n)) (v : Fin n) : Prop :=
  (r v).cost = ⊤ ∨
  g.model.IsWalkFrom s v (r v).route ∧ ↑(walkWeight g.model.w (r v).route) = value r v

theorem realizes_of_links (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n))
    (h : ∀ v, Link g s r v) (v : Fin n) : Realizes g s r v := by
  suffices ∀ k v, (r v).route.length ≤ k → Realizes g s r v from this _ v le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hlen
    have hv := h v
    unfold Link at hv
    split at hv
    · next eq =>
      subst v
      right
      rw [hv.2]
      exact ⟨⟨by simp,rfl,rfl⟩, by simp [value,hv.1]⟩
    · rcases hv with ⟨ht,_⟩ | ⟨u,he,hu,hc,hp⟩
      · exact Or.inl ht
      rw [hp,List.length_append,List.length_singleton] at hlen
      obtain ⟨hw,hd⟩ := (ih (r u).route.length (by omega) u le_rfl).resolve_left hu
      have edge : g.model.Adj u v := by simpa [Adj] using he
      right
      rw [hp]
      refine ⟨IsWalkFrom.append_step _ hw edge, ?_⟩
      rw [walkWeight_append_step _ hw edge, hd]
      simp [value,hc,Network.model]

/-- Every accepted label is a shortest distance and every stored finite
route realizes that distance. This applies to any producer of the labels. -/
theorem check_sound (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n)) (ok : check g s r) :
    ∀ v, g.model.IsShortestDist s v (value r v) ∧ Realizes g s r v := by
  obtain ⟨links,respects⟩ := (check_iff _ _ _).mp ok
  have h0 : value r s = 0 := by
    have h := links s
    simp only [Link, if_true] at h
    simp [value,h.1]
  intro v
  have h := realizes_of_links g s r links v
  refine ⟨⟨?_,?_⟩,h⟩
  · intro p hp
    simpa [h0] using g.model.le_add_walkWeight_of_respects respects p s v hp
  · rcases h with ht | ⟨hw,hd⟩
    · left
      simp [value,ht]
    · exact Or.inr ⟨_,hw,hd⟩

namespace Dijkstra

/-- Strengthen the checker condition by requiring every parent to be
settled. Its entire label is then unchanged by future improvements. -/
def Good (g : Network (Fin n)) (s : Fin n) (st : State n) : Prop :=
  let r := st.result.row
  ∀ v, if v = s then (r v).cost = 0 ∧ (r v).route = [s]
  else ((r v).cost = ⊤ ∧ (r v).route = []) ∨
    ∃ u, u ∉ st.pending ∧ (u,v) ∈ g.edges ∧ (r u).cost ≠ ⊤ ∧
      (r v).cost = (r u).cost + ↑(g.weight u v) ∧ (r v).route = (r u).route ++ [v]

theorem good_start (g : Network (Fin n)) (s : Fin n) : Good g s (start g s) := by
  intro v
  simp only [start, cache_get _ _ _ (List.mem_finRange _)]
  by_cases he : v = s
  · simp [he]
  rw [if_neg he,if_neg he]
  split
  · next h =>
    right
    exact ⟨s,by simp [(List.nodup_finRange n).mem_erase_iff],h,by simp,by simp,by simp⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem frozen (g : Network (Fin n)) (st : State n) (u v : Fin n)
    (h : value (settle g st u).result.row v = value st.result.row v) :
    (settle g st u).result.row v = st.result.row v := by
  have hle : (st.result.row v).cost ≤ ((settle g st u).result.row v).cost :=
    embed_le.mp (le_of_eq h.symm)
  simp only [settle, cache_get _ _ _ (List.mem_finRange _)] at hle ⊢
  split
  · next he =>
    rw [if_pos he] at hle
    unfold improve at hle ⊢
    dsimp only at hle ⊢
    split
    · next hlt => rw [if_pos hlt] at hle; exact False.elim (not_le.mpr hlt hle)
    · rfl
  · rfl

theorem good_settle (g : Network (Fin n)) (s : Fin n) (st : State n)
    (hn : st.pending.Nodup) (u : Fin n) (hg : Good g s st)
    (hs : s ∉ st.pending)
    (hf : ∀ v, v = u ∨ v ∉ st.pending → (settle g st u).result.row v = st.result.row v) :
    Good g s (settle g st u) := by
  intro v
  have hv := hg v
  split
  · next he =>
    subst v
    rw [hf s (.inr hs)]
    simpa using hv
  · next hne =>
    rw [if_neg hne] at hv
    by_cases frozenV : (settle g st u).result.row v = st.result.row v
    · rw [frozenV]
      rcases hv with h | ⟨a,ha,he,hn,hc,hp⟩
      · exact .inl h
      right
      refine ⟨a,fun h => ha (List.mem_of_mem_erase h),he,?_⟩
      rw [hf a (.inr ha)]
      exact ⟨hn,hc,hp⟩
    right
    refine ⟨u,by simp [settle,hn.mem_erase_iff],?_⟩
    rw [hf u (.inl rfl)]
    simp only [settle,cache_get _ _ _ (List.mem_finRange _)] at frozenV ⊢
    split at frozenV
    · next he =>
      rw [if_pos he]
      unfold improve at frozenV ⊢
      dsimp only at frozenV ⊢
      split at frozenV
      · next hlt =>
        rw [if_pos hlt]
        refine ⟨he,?_,rfl,rfl⟩
        intro ht
        simp [ht] at hlt
      · contradiction
    · contradiction

theorem loop_good (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg)
    (δ : Fin n → WithTop ℝ) (hδ : ∀ v, g.model.IsShortestDist s v (δ v))
    (k : Nat) (st : State n) (hn : st.pending.Nodup) (hg : Good g s st)
    (hi : g.model.DijkstraInvariant hnn s δ hδ (view st)) :
    Good g s (loop g k st) := by
  induction k generalizing st with
  | zero => exact hg
  | succ k ih =>
    rw [loop]
    split
    · exact hg
    · next u he =>
      have hu : u ∉ (view st).S := by simp [List.argmin_mem he]
      have hm : ∀ y, y ∉ (view st).S → (view st).d u ≤ (view st).d y := by
        intro y hy
        simp only [pending,not_not] at hy
        exact embed_le.mpr (List.le_of_mem_argmin (f := fun v => (st.result.row v).cost) hy he)
      have hi' := g.model.dijkstraSettle_invariant hnn s δ hδ _ hi u hu hm
      rw [← settle_view g st hn] at hi'
      refine ih _ (hn.erase u) (good_settle g s st hn u hg ((pending _ _).mp hi.hsS) ?_) hi'
      intro v hv
      have mem : v ∈ (view (settle g st u)).S := by
        simp only [pending, settle, hn.mem_erase_iff]
        tauto
      apply frozen
      refine (hi'.hsettled v mem).trans (Eq.symm ?_)
      rcases hv with rfl | hv
      · exact g.model.extractMin_correct_of_invariant hnn s δ hδ _ hi _ hu hm
      · exact hi.hsettled v ((pending _ _).mpr hv)

end Dijkstra
open Dijkstra

/-- Even if there are zero-cost ties, every Dijkstra run supplies its own
independently checkable shortest-path tree. -/
theorem dijkstraRun_checked (g : Network (Fin n)) (s : Fin n) (hnn : g.model.Nonneg) :
    check g s (dijkstraRun g s).row := by
  rw [check_iff]
  constructor
  · have hδ := g.model.relaxDist_isShortestDist (g.model.noNegCycle_of_nonneg hnn) s
    have hi := g.model.dijkstraInit_invariant hnn s _ hδ
    rw [← start_view g s] at hi
    have good := loop_good g s hnn _ hδ n _ ((List.nodup_finRange n).erase s) (good_start g s) hi
    intro v
    unfold Link dijkstraRun
    have hv := good v
    split
    · next h => simpa only [if_pos h] using hv
    · next h =>
      rw [if_neg h] at hv
      rcases hv with h0 | ⟨u,_,hp⟩
      · exact Or.inl h0
      · exact Or.inr ⟨u,hp⟩
  · intro u v he
    exact IsShortestDist.le_add_edge g.model (dijkstraRun_correct g s u hnn)
      (dijkstraRun_correct g s v hnn) he


/-- Following an actual parent strictly decreases a natural rank. A cycle
would violate this inequality, even when all its edge weights are zero. -/
theorem parent_rank (g : Network (Fin n)) (s : Fin n) (r : Row (Fin n)) (ok : check g s r)
    (u v : Fin n) (hp : (r v).route.reverse[1]? = some u) :
    (r u).route.length < (r v).route.length := by
  have hv := ((check_iff _ _ _).mp ok).1 v
  unfold Link at hv
  split at hv
  · simp [hv.2] at hp
  · rcases hv with ⟨_,h⟩ | ⟨p,_,hf,_,he⟩
    · simp [h] at hp
    have last := (((check_sound _ _ _ ok p).2).resolve_left hf).1.last
    obtain ⟨xs,hxs⟩ := List.getLast?_eq_some_iff.mp last
    simp [he,hxs] at hp
    subst u
    simp [he]

namespace BF

/-- A scan copies an old label or appends one verified edge. A frozen
previous row is essential here, including when the graph has self-loops. -/
theorem scan_realizes (g : Network (Fin n)) (s : Fin n) (prev : Row (Fin n))
    (hp : ∀ v, Realizes g s prev v) (es : List (Fin n × Fin n))
    (hes : es ⊆ g.edges) (out : Row (Fin n)) (ho : ∀ v, Realizes g s out v) :
    ∀ v, Realizes g s (scan g prev es out).1 v := by
  induction es generalizing out with
  | nil => exact ho
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have he : g.model.Adj u v := by
      rw [Adj,Network.edge]
      exact hes (List.mem_cons_self)
    apply ih (fun _ h => hes (List.mem_cons_of_mem _ h))
    intro z
    by_cases hz : z = v
    · subst z
      simp only [Realizes,value, Function.update_self, improve]
      split
      · next h =>
        have hu : (prev u).cost ≠ ⊤ := by intro ht; simp [ht] at h
        obtain ⟨hw,hd⟩ := (hp u).resolve_left hu
        refine Or.inr ⟨IsWalkFrom.append_step _ hw he,?_⟩
        rw [walkWeight_append_step _ hw he,hd]
        simp [value,Network.model]
      · exact ho v
    · simpa only [Realizes,value, Function.update_of_ne hz] using ho z

theorem rounds_realizes (g : Network (Fin n)) (s : Fin n) (k : Nat) :
    ∀ v, Realizes g s (rounds g (List.finRange n) s k).row v := by
  induction k with
  | zero =>
    intro v
    simp only [rounds, Realizes, value, initial]
    split
    · next he => subst v; exact .inr ⟨⟨by simp,rfl,rfl⟩,by simp⟩
    · exact .inl rfl
  | succ k ih =>
    have hc (r : Row (Fin n)) : cache (List.finRange n) r = r :=
      funext fun v => cache_get _ _ _ (List.mem_finRange v)
    simp only [rounds,hc]
    exact scan_realizes g s _ ih _ (by exact fun _ h => h) _ ih
end BF

theorem bellmanFordRun_paths (g : Network (Fin n)) (s : Fin n) (r : Run n)
    (ok : (bellmanFordRun g s).1 = some r) : ∀ v, Realizes g s r.row v := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [BF.run] at hp
  split at hp
  · cases hp
    exact BF.rounds_realizes g s _
  · contradiction

end CLRS.Experiments.Graph
