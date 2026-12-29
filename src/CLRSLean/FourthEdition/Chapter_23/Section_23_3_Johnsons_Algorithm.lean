import Mathlib
import CLRSLean.FourthEdition.Chapter_23.Section_23_1_All_Pairs_Model
import CLRSLean.FourthEdition.Chapter_22.Section_22_3_Dijkstra

/-!
# 23.3. Johnson's algorithm for sparse graphs

Johnson's algorithm computes all-pairs shortest paths in a weighted directed
graph with no negative-weight cycles.  It works in three stages:

1. **Potential via Bellman-Ford**: add a new source vertex {lit}`s` with zero-weight
   edges to every vertex, run Bellman-Ford from {lit}`s`, and set {lit}`h(v) = delta(s, v)`.
   The potential theorem assumes {lit}`NoNegCycle`. The
   [sparse execution](CLRSLean/FourthEdition/Chapter_23/Section_23_3_Johnsons_Algorithm/Sparse/) detects failure before reweighting.

2. **Reweighting**: define a new weight function {lit}`w^(u,v) = w(u,v) + h(u) - h(v)`.
   By the triangle inequality of shortest paths, {lit}`w^ >= 0` for every edge,
   so Dijkstra's algorithm can be used from every vertex.

3. **|V| x Dijkstra**: run Dijkstra from every vertex on the reweighted graph
   and recover the true distances via {lit}`delta(u,v) = delta^(u,v) - h(u) + h(v)`.

Main results:

- Theorem {lit}`reweightedWeight_nonneg`: reweighted edge weights are nonnegative.
- Theorem {lit}`reweightedWalkWeight_eq`: {lit}`w^(p) = w(p) + h(u) - h(v)` for any
  walk {lit}`p` from {lit}`u` to {lit}`v` (telescoping property).
- Theorem {lit}`reweighted_isShortestDist`: reweighted shortest distances equal
  original distances shifted by {lit}`h(u) - h(v)`.
- Theorem {lit}`noNegCycle_johnsonAugmentedGraph_iff`: adding the super-source
  preserves and reflects absence of negative cycles.
- Lemma {lit}`johnsonPotential_triangle`: the Bellman-Ford potential satisfies
  {lit}`h(v) ≤ h(u) + w(u, v)` for every edge {lit}`(u, v)`.
- Theorem {lit}`johnsonDist_isShortestDist` proves distance restoration using
  Bellman-Ford as the reference solver on the reweighted graph.
- Theorem {lit}`johnsonAllPairsDist_correct` proves **CLRS Theorem 23.5** for
  the Dijkstra loop via {lit}`johnsonAllPairsDist_eq_johnsonDist`.
- Lemma {lit}`johnsonAugmentedGraph_edges_card`: the augmented graph has {lit}`|V| + |E|` edges.
- Theorem {lit}`johnsonCost_eq`: an independent heap-backend budget
  {lit}`|V|·(|V| + |E|)·(log₂|V| + 2)`. This formula alone does not count
  a concrete queue or stored distance table.
- Theorem {lit}`johnsonCost_le`: the {lit}`2·|V|·(|V| + |E|)·(log₂|V| + 1)` O-bound corollary.

The indexed execution counts the augmented Bellman–Ford edge visits,
all sparse Dijkstra runs and distance restoration. It shares one adjacency
representation across sources and assumes primitive real arithmetic.
-/

namespace CLRS
namespace Chapter24
open Finset

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

/-! ## Johnson's algorithm preliminary definitions -/

/-- The **augmented graph** for Johnson's algorithm: add a fresh source vertex
{lit}`none` with zero-weight edges to every original vertex.

All original edges are preserved, with the original weights.  There are no
edges entering {lit}`none`, so any negative cycle in the original graph remains a
negative cycle (and no new negative cycles are introduced). -/
noncomputable def johnsonAugmentedGraph : WeightedGraph (Option V) :=
  { edges := (Finset.image (fun (v : V) => (none, some v)) Finset.univ) ∪
             (Finset.image (fun ((u, v) : V × V) => (some u, some v)) G.edges)
  , w := fun u v =>
      match u, v with
      | some u, some v => G.w u v
      | _, _ => 0
  }

@[simp] theorem mem_edges_johnsonAugmentedGraph_source (v : V) :
    (none, some v) ∈ G.johnsonAugmentedGraph.edges := by
  unfold johnsonAugmentedGraph; simp

@[simp] theorem mem_edges_johnsonAugmentedGraph_edge (u v : V) :
    (some u, some v) ∈ G.johnsonAugmentedGraph.edges ↔ (u, v) ∈ G.edges := by
  unfold johnsonAugmentedGraph; simp

/-- There are no edges entering {lit}`none` in the augmented graph. -/
theorem no_incoming_to_none_johnsonAugmentedGraph (u : Option V) :
    (u, none) ∉ G.johnsonAugmentedGraph.edges := by
  unfold johnsonAugmentedGraph; simp

/-! ## Reweighting with a potential function -/

/-- The reweighted weight function {lit}`w^(u,v) = w(u,v) + h(u) - h(v)`, where
{lit}`h : V -> RR` is a potential function (typically {lit}`delta(s, .)` from Bellman-Ford). -/
def reweightedWeight (h : V → ℝ) (u v : V) : ℝ :=
  G.w u v + h u - h v

@[simp] theorem reweightedWeight_eq (h : V → ℝ) (u v : V) :
    G.reweightedWeight h u v = G.w u v + h u - h v := rfl

/-- The **reweighted graph** {lit}`G^` has the same edge set as {lit}`G` but with the
reweighted weight function {lit}`w^`. -/
noncomputable def reweightedGraph (h : V → ℝ) : WeightedGraph V :=
  { edges := G.edges
  , w := G.reweightedWeight h
  }

@[simp] theorem edges_reweightedGraph (h : V → ℝ) :
    (G.reweightedGraph h).edges = G.edges := rfl

@[simp] theorem w_reweightedGraph (h : V → ℝ) (u v : V) :
    (G.reweightedGraph h).w u v = G.reweightedWeight h u v := rfl

/-- **Telescoping property.**  For any walk {lit}`p` from {lit}`u` to {lit}`v`, the reweighted
walk weight equals the original walk weight plus {lit}`h(u) - h(v)`. -/
theorem reweightedWalkWeight_eq (h : V → ℝ) (u v : V) (p : List V)
    (hp : G.IsWalkFrom u v p) : walkWeight (G.reweightedWeight h) p = walkWeight G.w p + h u - h v := by
  induction p generalizing u v with
  | nil => exact absurd rfl hp.ne_nil
  | cons a as ih =>
    have ha_u : a = u := by
      have hh := hp.head; simpa using hh
    rw [ha_u]
    rw [ha_u] at hp
    cases as with
    | nil =>
      have hv_u : v = u := by
        have hl := hp.last; simp at hl; exact hl.symm
      rw [hv_u]; simp [walkWeight]
    | cons b bs =>
      have h_chain : List.IsChain G.Adj (u :: b :: bs) := hp.chain
      have h_chain_rest : List.IsChain G.Adj (b :: bs) := by
        cases h_chain with
        | cons_cons _ htail => exact htail
      have h_walk_rest : G.IsWalkFrom b v (b :: bs) :=
        ⟨h_chain_rest, by simp, by simpa using hp.last⟩
      simp [walkWeight, reweightedWeight]
      rw [ih b v h_walk_rest]
      ring

/-- **Nonnegativity of reweighted weights.**  If the potential {lit}`h` satisfies
the triangle inequality {lit}`h(v) <= h(u) + w(u, v)` for every edge {lit}`(u, v)`, then
every reweighted edge weight is nonnegative. -/
theorem reweightedWeight_nonneg (h : V → ℝ)
    (h_triangle : ∀ u v, (u, v) ∈ G.edges → h v ≤ h u + G.w u v) :
    ∀ u v, (u, v) ∈ G.edges → 0 ≤ G.reweightedWeight h u v := by
  intro u v h_edge
  dsimp [reweightedWeight]
  have hineq : h v ≤ h u + G.w u v := h_triangle u v h_edge
  linarith

/-! ## Walk equivalence: original graph ↔ reweighted graph -/

lemma IsWalkFrom_reweighted_iff (h : V → ℝ) (u v : V) (p : List V) :
    (G.reweightedGraph h).IsWalkFrom u v p ↔ G.IsWalkFrom u v p := by
  constructor <;> intro hp <;> exact ⟨hp.chain, hp.head, hp.last⟩

/-! ## Lift telescoping property to WithTop ℝ -/

lemma reweightedWalkWeight_eq_withtop (h : V → ℝ) (u v : V) (p : List V)
    (hp : G.IsWalkFrom u v p) :
    (walkWeight (G.reweightedWeight h) p : WithTop ℝ) =
      (walkWeight G.w p : WithTop ℝ) + (h u : WithTop ℝ) - (h v : WithTop ℝ) := by
  have h_rw := reweightedWalkWeight_eq G h u v p hp
  calc
    (walkWeight (G.reweightedWeight h) p : WithTop ℝ) =
        ((walkWeight G.w p + h u - h v : ℝ) : WithTop ℝ) := by exact_mod_cast h_rw
    _ = (walkWeight G.w p : WithTop ℝ) + (h u : WithTop ℝ) - (h v : WithTop ℝ) := by simp

/-! ## WithTop helpers -/

private lemma add_sub_cancel {a b c : WithTop ℝ} (hc : c ≠ ⊤) (h : a + c ≤ b + c) : a ≤ b :=
  (WithTop.add_le_add_iff_right hc).mp h

private lemma add_sub_assoc {a b c : WithTop ℝ} (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    (a + b) - c = a + (b - c) := by
  have ⟨b', hb'⟩ := Option.ne_none_iff_exists'.mp hb
  have ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp hc
  subst hb' hc'
  by_cases ha : a = ⊤
  · subst ha
    calc
      ((⊤ : WithTop ℝ) + (b' : WithTop ℝ)) - (c' : WithTop ℝ) = (⊤ : WithTop ℝ) - (c' : WithTop ℝ) := by simp
      _ = (⊤ : WithTop ℝ) := by simp
      _ = (⊤ : WithTop ℝ) + ((b' : WithTop ℝ) - (c' : WithTop ℝ)) := by rw [WithTop.top_add]
  · have ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp ha
    subst ha'
    -- ℝ equality: (a'+b'-c') = (a'+(b'-c')) in ℝ, lifted to WithTop ℝ
    calc
      ((a' : ℝ) : WithTop ℝ) + ((b' : ℝ) : WithTop ℝ) - ((c' : ℝ) : WithTop ℝ) =
          (((a' + b' - c' : ℝ) : ℝ) : WithTop ℝ) := by simp
      _ = (((a' + (b' - c') : ℝ) : ℝ) : WithTop ℝ) := by rw [show (a' + b' - c' : ℝ) = (a' + (b' - c') : ℝ) by ring]
      _ = ((a' : ℝ) : WithTop ℝ) + (((b' : ℝ) : WithTop ℝ) - ((c' : ℝ) : WithTop ℝ)) := by simp

/-! ## Shortest-path preservation under reweighting -/

/-- **Shortest-path preservation.**  For any potential {lit}`h`, the reweighted
shortest distance equals the original shortest distance shifted by
{lit}`h(u) - h(v)`.  This holds without any feasibility assumption on {lit}`h`. -/
theorem reweighted_isShortestDist (h : V → ℝ) (u v : V) (d : WithTop ℝ) :
    (G.reweightedGraph h).IsShortestDist u v
      (d + (h u : WithTop ℝ) - (h v : WithTop ℝ)) ↔
    G.IsShortestDist u v d := by
  have h_fin_hu : (h u : WithTop ℝ) ≠ ⊤ := by simp
  have h_fin_hv : (h v : WithTop ℝ) ≠ ⊤ := by simp
  have h_fin_diff : ((h u : WithTop ℝ) - (h v : WithTop ℝ)) ≠ ⊤ := by simp
  have h_walk_iff := IsWalkFrom_reweighted_iff G h
  have h_rw_eq := reweightedWalkWeight_eq_withtop G h
  constructor
  · intro h_rsd; rcases h_rsd with ⟨h_lower, h_att⟩; constructor
    · intro p hp
      have hp_hat : (G.reweightedGraph h).IsWalkFrom u v p := (h_walk_iff u v p).mpr hp
      have h_bound := h_lower p hp_hat
      have h_rw' := h_rw_eq u v p hp
      have h_bound' : d + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) ≤
          (walkWeight G.w p : WithTop ℝ) + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) := by
        -- Regroup using add_sub_assoc and use h_bound + h_rw'
        simpa [add_sub_assoc h_fin_hu h_fin_hv] using
          calc
            d + (h u : WithTop ℝ) - (h v : WithTop ℝ) ≤
                (walkWeight (G.reweightedWeight h) p : WithTop ℝ) := h_bound
            _ = (walkWeight G.w p : WithTop ℝ) + (h u : WithTop ℝ) - (h v : WithTop ℝ) := h_rw'
      exact add_sub_cancel h_fin_diff h_bound'
    · rcases h_att with (h_dtop | ⟨p, hp_hat, hpw⟩)
      · -- h_dtop: (d + h_u - h_v) = ⊤ in reweighted graph
        -- Need: d = ⊤ in original graph.  Since h_u, h_v are finite,
        -- (d + h_u) - h_v = ⊤ implies d + h_u = ⊤, which implies d = ⊤.
        by_cases hd_top : d = ⊤
        · exact Or.inl hd_top
        · exfalso
          -- d ≠ ⊤, h_u ≠ ⊤, h_v ≠ ⊤ → d + h_u - h_v ≠ ⊤, contradicting h_dtop
          have h_sum_fin : d + (h u : WithTop ℝ) - (h v : WithTop ℝ) ≠ ⊤ := by
            -- All three are finite ℝ values, so the sum is finite
            -- Proof: case analysis to extract the ℝ values
            rcases Option.ne_none_iff_exists'.mp hd_top with ⟨d', hd'⟩
            rcases Option.ne_none_iff_exists'.mp h_fin_hu with ⟨hu', hhu'⟩
            rcases Option.ne_none_iff_exists'.mp h_fin_hv with ⟨hv', hhv'⟩
            rw [hd', hhu', hhv']
            simp
          exact h_sum_fin h_dtop
      · right
        have hp : G.IsWalkFrom u v p := (h_walk_iff u v p).mp hp_hat
        have h_rw' := h_rw_eq u v p hp
        have hpw' : (walkWeight G.w p : WithTop ℝ) = d := by
          have h_eq : (walkWeight G.w p : WithTop ℝ) + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) =
              d + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) := by
            calc
              (walkWeight G.w p : WithTop ℝ) + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) =
                  (walkWeight G.w p : WithTop ℝ) + (h u : WithTop ℝ) - (h v : WithTop ℝ) := by
                rw [add_sub_assoc h_fin_hu h_fin_hv]
              _ = (walkWeight (G.reweightedWeight h) p : WithTop ℝ) := by symm; exact h_rw'
              _ = d + (h u : WithTop ℝ) - (h v : WithTop ℝ) := hpw
              _ = d + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) := by
                rw [add_sub_assoc h_fin_hu h_fin_hv]
          apply le_antisymm
          · apply add_sub_cancel h_fin_diff; exact h_eq.le
          · apply add_sub_cancel h_fin_diff; exact h_eq.ge
        refine ⟨p, hp, hpw'⟩
  · intro h_sd; rcases h_sd with ⟨h_lower, h_att⟩; constructor
    · intro p hp_hat
      have hp : G.IsWalkFrom u v p := (h_walk_iff u v p).mp hp_hat
      have h_rw' := h_rw_eq u v p hp
      rw [add_sub_assoc h_fin_hu h_fin_hv]
      have h_add_both : d + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) ≤
          (walkWeight G.w p : WithTop ℝ) + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) := by
        gcongr; exact h_lower p hp
      calc
        d + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) ≤
            (walkWeight G.w p : WithTop ℝ) + ((h u : WithTop ℝ) - (h v : WithTop ℝ)) := h_add_both
        _ = (walkWeight G.w p : WithTop ℝ) + (h u : WithTop ℝ) - (h v : WithTop ℝ) := by
          rw [add_sub_assoc h_fin_hu h_fin_hv]
        _ = (walkWeight (G.reweightedWeight h) p : WithTop ℝ) := h_rw'.symm
    · rcases h_att with (h_dtop | ⟨p, hp, hpw⟩)
      · -- h_dtop: d = ⊤ in original graph
        -- Need: d + h_u - h_v = ⊤ in reweighted graph
        refine Or.inl ?_
        rw [h_dtop]; simp
      · right
        have hp_hat : (G.reweightedGraph h).IsWalkFrom u v p := (h_walk_iff u v p).mpr hp
        have h_rw' := h_rw_eq u v p hp
        refine ⟨p, hp_hat, ?_⟩
        calc
          (walkWeight (G.reweightedWeight h) p : WithTop ℝ) =
              (walkWeight G.w p : WithTop ℝ) + (h u : WithTop ℝ) - (h v : WithTop ℝ) := h_rw'
          _ = d + (h u : WithTop ℝ) - (h v : WithTop ℝ) := by rw [hpw]

/-! ## Negative-cycle equivalence for the augmented graph -/

/-- No edge in {lit}`johnsonAugmentedGraph` targets {lit}`none`. -/
lemma adj_target_ne_none (u v : Option V)
    (h_adj : G.johnsonAugmentedGraph.Adj u v) : v ≠ none := by
  rintro rfl
  exact G.no_incoming_to_none_johnsonAugmentedGraph u h_adj

/-- If a chain in {lit}`johnsonAugmentedGraph` does **not** start at {lit}`none`, then
{lit}`none` never appears in the chain. -/
lemma chain_no_none (l : List (Option V))
    (h_chain : List.IsChain G.johnsonAugmentedGraph.Adj l)
    (h_head_ne_none : l.head? ≠ some none) : none ∉ l := by
  induction l with
  | nil => simp
  | cons x l' ih =>
    rw [List.isChain_cons] at h_chain
    rcases h_chain with ⟨h_adj, h_chain_tail⟩
    have hx_ne_none : x ≠ none := by
      intro h_eq; subst h_eq; apply h_head_ne_none; simp
    have h_l'_head_ne_none : l'.head? ≠ some none := by
      intro h_eq
      have h_mem : none ∈ l'.head? := by rw [h_eq]; simp
      have h_adj_x_none : G.johnsonAugmentedGraph.Adj x none := h_adj none h_mem
      exact adj_target_ne_none G x none h_adj_x_none rfl
    have h_none_notin_l' : none ∉ l' := ih h_chain_tail h_l'_head_ne_none
    intro h
    cases h with
    | head _ => exact hx_ne_none rfl
    | tail _ h_mem => exact h_none_notin_l' h_mem

/-- The only walk from {lit}`none` to {lit}`none` in the augmented graph is {lit}`[none]`. -/
lemma walk_from_none_to_none_singleton (c : List (Option V))
    (hc : G.johnsonAugmentedGraph.IsWalkFrom none none c) : c = [none] := by
  have h_last : c.getLast? = some none := hc.last
  rcases List.getLast?_eq_some_iff.mp h_last with ⟨c₁, hc_eq⟩
  subst hc_eq
  by_cases h_c₁_empty : c₁ = []
  · subst h_c₁_empty; simp
  · have h_chain : List.IsChain G.johnsonAugmentedGraph.Adj (c₁ ++ [none]) := hc.chain
    rw [List.isChain_append] at h_chain
    rcases h_chain with ⟨_, _, h_adj_cond⟩
    have h_c₁_last_some : c₁.getLast? ≠ none := by
      intro h_eq; apply h_c₁_empty
      exact (List.getLast?_eq_none_iff.mp h_eq)
    rcases Option.ne_none_iff_exists'.mp h_c₁_last_some with ⟨last_c₁, h_last_c₁⟩
    have h_adj_last_none : G.johnsonAugmentedGraph.Adj last_c₁ none :=
      h_adj_cond last_c₁ (by rw [h_last_c₁]; simp) none (by simp)
    exfalso
    exact (adj_target_ne_none G last_c₁ none h_adj_last_none) rfl

theorem isWalkFrom_johnson_lift {s v : V} {p : List V} (hp : G.IsWalkFrom s v p) :
    G.johnsonAugmentedGraph.IsWalkFrom (some s) (some v) (p.map some) := by
  refine ⟨?_, by simp [hp.head], by simp [hp.last]⟩
  simp [List.isChain_map, Adj]
  exact hp.chain

theorem walkWeight_johnson_lift (p : List V) :
    walkWeight G.johnsonAugmentedGraph.w (p.map some) = walkWeight G.w p := by
  induction p with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, walkWeight_cons_cons] at ih ⊢
      rw [ih]
      rfl

/-- Every edge in the Johnson-augmented graph targets an original vertex. -/
lemma edge_target_some {u v : Option V}
    (h : (u, v) ∈ G.johnsonAugmentedGraph.edges) : ∃ v', v = some v' :=
  Option.ne_none_iff_exists'.mp (G.adj_target_ne_none u v h)

/-- A walk between original vertices never visits the super-source. Recover its
original vertex list and use the lifting identity for its weight. -/
lemma walk_johnsonAugmented_some_projection (a b : V) (c : List (Option V))
    (hc : G.johnsonAugmentedGraph.IsWalkFrom (some a) (some b) c) :
    ∃ (c' : List V), G.IsWalkFrom a b c' ∧
      walkWeight G.johnsonAugmentedGraph.w c = walkWeight G.w c' := by
  have hnone := G.chain_no_none c hc.chain (by simp [hc.head])
  let p := c.map (fun x => x.getD a)
  have hmap : p.map some = c := by
    simp only [p, List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro x hx
    cases x with
    | none => exact False.elim (hnone hx)
    | some x => rfl
  rw [← hmap] at hc ⊢
  refine ⟨p, ⟨?_, ?_, ?_⟩, G.walkWeight_johnson_lift p⟩
  · have chain := hc.chain
    simp [List.isChain_map, Adj] at chain
    exact chain
  · simpa using hc.head
  · simpa using hc.last

/-- If {lit}`G` has no negative cycles, then {lit}`johnsonAugmentedGraph` also has none. -/
lemma noNegCycle_johnsonAugmentedGraph (hNC : G.NoNegCycle) :
    G.johnsonAugmentedGraph.NoNegCycle := by
  intro x c hc
  cases x with
  | none =>
    have h_single : c = [none] := walk_from_none_to_none_singleton G c hc
    subst h_single; simp [walkWeight]
  | some x' =>
    obtain ⟨p,hp,hw⟩ := G.walk_johnsonAugmented_some_projection x' x' c hc
    rw [hw]
    exact hNC x' p hp

theorem noNegCycle_johnsonAugmentedGraph_iff :
    G.johnsonAugmentedGraph.NoNegCycle ↔ G.NoNegCycle := by
  refine ⟨?_, G.noNegCycle_johnsonAugmentedGraph⟩
  intro h v p hp
  rw [← G.walkWeight_johnson_lift p]
  exact h _ _ (G.isWalkFrom_johnson_lift hp)

/-! ## Johnson potential via Bellman-Ford on the augmented graph -/

/-- A direct walk from {lit}`none` to {lit}`some v` in the augmented graph. -/
lemma isWalkFrom_none_some (v : V) :
    G.johnsonAugmentedGraph.IsWalkFrom none (some v) [none, some v] := by
  exact ⟨by simp [Adj], rfl, rfl⟩

/-- A single edge from the super-source already witnesses finiteness after the
first relaxation, even if the graph has a negative cycle. -/
lemma johnsonRelaxDist_finite (v : V) :
    G.johnsonAugmentedGraph.relaxDist none (Fintype.card (Option V) - 1) (some v) ≠ ⊤ := by
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have h := G.johnsonAugmentedGraph.relaxDist_le_walkWeight none
    (Fintype.card (Option V) - 1) _ _ (G.isWalkFrom_none_some v)
    (by simp only [List.length_cons, List.length_nil, Fintype.card_option]; omega)
  intro htop
  rw [htop] at h
  simp at h

/-- The potential is finite at every original vertex. -/
lemma johnsonPotential_finite (_hNC : G.NoNegCycle) (v : V) :
    G.johnsonAugmentedGraph.relaxDist none (Fintype.card (Option V) - 1) (some v) ≠ ⊤ :=
  G.johnsonRelaxDist_finite v

/-- Finiteness for the original potential interface. -/
lemma relaxDist_none_some_ne_top (hNC : G.NoNegCycle) (v : V) :
    G.johnsonAugmentedGraph.relaxDist none
      (Fintype.card (Option V) - 1) (some v) ≠ ⊤ :=
  G.johnsonPotential_finite hNC v

/-- The **Johnson potential** {lit}`h(v)` is the shortest-path distance from
{lit}`none` to {lit}`some v` in the augmented graph, computed by Bellman-Ford. -/
noncomputable def johnsonPotential (hNC : G.NoNegCycle) (v : V) : ℝ :=
  (G.johnsonAugmentedGraph.relaxDist none
    (Fintype.card (Option V) - 1) (some v)).untop
    (relaxDist_none_some_ne_top G hNC v)

/-- The potential cast to {lit}`WithTop ℝ` equals the Bellman-Ford relaxation. -/
lemma johnsonPotential_eq (hNC : G.NoNegCycle) (v : V) :
    (G.johnsonPotential hNC v : WithTop ℝ) =
    G.johnsonAugmentedGraph.relaxDist none
      (Fintype.card (Option V) - 1) (some v) := by
  unfold johnsonPotential
  simp

/-- The Johnson potential is the shortest-path distance from {lit}`none` to {lit}`some v`
in the augmented graph. -/
lemma johnsonPotential_isShortestDist (hNC : G.NoNegCycle) (v : V) :
    G.johnsonAugmentedGraph.IsShortestDist none (some v)
      (G.johnsonPotential hNC v) := by
  rw [johnsonPotential_eq G hNC]
  have h_no_neg : G.johnsonAugmentedGraph.NoNegCycle :=
    noNegCycle_johnsonAugmentedGraph G hNC
  exact G.johnsonAugmentedGraph.relaxDist_isShortestDist h_no_neg none (some v)

/-! ## Triangle inequality for the Johnson potential -/

/-- **Triangle inequality for the Johnson potential.**  For every edge
{lit}`(u, v)` in {lit}`G`, we have {lit}`h(v) ≤ h(u) + w(u, v)`. -/
lemma johnsonPotential_triangle (hNC : G.NoNegCycle) (u v : V)
    (h_edge : (u, v) ∈ G.edges) :
    G.johnsonPotential hNC v ≤ G.johnsonPotential hNC u + G.w u v := by
  have he := (G.mem_edges_johnsonAugmentedGraph_edge u v).mpr h_edge
  have h := IsShortestDist.le_add_edge G.johnsonAugmentedGraph
    (G.johnsonPotential_isShortestDist hNC u) (G.johnsonPotential_isShortestDist hNC v) he
  change (G.johnsonPotential hNC v : WithTop ℝ) ≤
    (G.johnsonPotential hNC u : WithTop ℝ) + (G.w u v : WithTop ℝ) at h
  exact_mod_cast h

/-! ## Nonnegativity of the reweighted graph -/

/-- With the Johnson potential, every edge weight in the reweighted graph
is nonnegative, satisfying Dijkstra's precondition. -/
lemma reweightedGraph_nonneg (hNC : G.NoNegCycle) :
    (G.reweightedGraph (G.johnsonPotential hNC)).Nonneg := by
  exact G.reweightedWeight_nonneg _ (G.johnsonPotential_triangle hNC)

/-- With the Johnson potential, the reweighted graph has no negative cycles. -/
lemma reweightedGraph_noNegCycle (hNC : G.NoNegCycle) :
    (G.reweightedGraph (G.johnsonPotential hNC)).NoNegCycle :=
  noNegCycle_of_nonneg (G := G.reweightedGraph (G.johnsonPotential hNC)) (G.reweightedGraph_nonneg hNC)

/-! ## Johnson's all-pairs shortest paths -/

/-- A {lit}`WithTop ℝ` algebra identity for finite adjustments. -/
private lemma add_sub_add_sub_eq (a : WithTop ℝ) (b c : ℝ) :
    a = (a + (c : WithTop ℝ) - (b : WithTop ℝ)) + (b : WithTop ℝ) - (c : WithTop ℝ) := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a => simp

/-- **Johnson's all-pairs shortest-path distance.**  Run Bellman-Ford from {lit}`u`
in the reweighted graph, then adjust by {lit}`h(v) - h(u)`. -/
noncomputable def johnsonDist (hNC : G.NoNegCycle) (u v : V) : WithTop ℝ :=
  let h := G.johnsonPotential hNC
  let d_hat := (G.reweightedGraph h).relaxDist u (Fintype.card V - 1) v
  d_hat + (h v : WithTop ℝ) - (h u : WithTop ℝ)

/-- **Theorem (Johnson correctness).**  {lit}`johnsonDist hNC u v` equals the
shortest-path distance {lit}`δ(u, v)` in the original graph {lit}`G`.  (CLRS Theorem 23.5) -/
theorem johnsonDist_isShortestDist (hNC : G.NoNegCycle) (u v : V) :
    G.IsShortestDist u v (G.johnsonDist hNC u v) := by
  let h := G.johnsonPotential hNC
  have h_no_neg : (G.reweightedGraph h).NoNegCycle := G.reweightedGraph_noNegCycle hNC
  let d_hat := (G.reweightedGraph h).relaxDist u (Fintype.card V - 1) v
  have h_sd_dhat : (G.reweightedGraph h).IsShortestDist u v d_hat :=
    (G.reweightedGraph h).relaxDist_isShortestDist h_no_neg u v
  unfold johnsonDist
  have h_algebra : ((d_hat + (h v : WithTop ℝ) - (h u : WithTop ℝ)) +
      (h u : WithTop ℝ) - (h v : WithTop ℝ)) = d_hat :=
    (add_sub_add_sub_eq d_hat (h u) (h v)).symm
  have h_equiv := G.reweighted_isShortestDist h u v
    (d_hat + (h v : WithTop ℝ) - (h u : WithTop ℝ))
  rw [← h_algebra] at h_sd_dhat
  exact h_equiv.mp h_sd_dhat

theorem johnsonReweightedNonneg (hNC : G.NoNegCycle) :
    (G.reweightedGraph (G.johnsonPotential hNC)).Nonneg :=
  G.reweightedGraph_nonneg hNC

/-! ## Johnson all-pairs distance -/

noncomputable def johnsonAllPairsDist (hNC : G.NoNegCycle) (u v : V) : WithTop ℝ :=
  let h := G.johnsonPotential hNC
  let G_hat := G.reweightedGraph h
  let st := G_hat.dijkstraLoop u (Fintype.card V)
  let d_hat := st.d v
  d_hat + (h v : WithTop ℝ) - (h u : WithTop ℝ)

/-! ## End-to-end correctness -/

/-- The Dijkstra loop produces the same restored distance as the reference
solver, including infinity when the target is unreachable. -/
theorem johnsonAllPairsDist_eq_johnsonDist (hNC : G.NoNegCycle) (u v : V) :
    G.johnsonAllPairsDist hNC u v = G.johnsonDist hNC u v := by
  let H := G.reweightedGraph (G.johnsonPotential hNC)
  have h := H.dijkstraLoop_correct (G.johnsonReweightedNonneg hNC) u
    (H.relaxDist u (Fintype.card V - 1))
    (H.relaxDist_isShortestDist (G.reweightedGraph_noNegCycle hNC) u)
    (Fintype.card V) le_rfl v
  exact congrArg (fun d => d + (G.johnsonPotential hNC v : WithTop ℝ) -
    (G.johnsonPotential hNC u : WithTop ℝ)) h

theorem johnsonAllPairsDist_correct (hNC : G.NoNegCycle) (u v : V) :
    G.IsShortestDist u v (G.johnsonAllPairsDist hNC u v) := by
  rw [G.johnsonAllPairsDist_eq_johnsonDist hNC]
  exact G.johnsonDist_isShortestDist hNC u v

/-! ## Work bound: O(V² log V + V E log V)

The augmented graph has {lit}`|V| + 1` vertices and {lit}`|V| + |E|` edges. Bellman-Ford
therefore makes {lit}`|V|` relaxation rounds. The independent budget below adds
{lit}`|V|` Dijkstra calls at the binary-heap rate from Section 22.3. The checked
sparse execution also scans the augmented edges once for negative cycles. -/

/-- The two image components of {lit}`johnsonAugmentedGraph.edges` are disjoint:
edges out of {lit}`none` never collide with lifted original edges. -/
lemma johnsonAugmentedGraph_edges_disjoint (G : WeightedGraph V) :
    Disjoint (Finset.image (fun (v : V) => (none, some v)) (Finset.univ : Finset V))
      (Finset.image (fun ((u, v) : V × V) => (some u, some v)) G.edges) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  rcases Finset.mem_image.mp heA with ⟨v, _, rfl⟩
  rcases Finset.mem_image.mp heB with ⟨p, _, h⟩
  have hnone : some p.1 = none := congrArg Prod.fst h
  simp at hnone

/-- The augmented graph has {lit}`|V| + |E|` edges: {lit}`|V|` zero-weight edges out of
{lit}`none` plus the {lit}`|E|` original edges. -/
lemma johnsonAugmentedGraph_edges_card (G : WeightedGraph V) :
    G.johnsonAugmentedGraph.edges.card = Fintype.card V + G.edges.card := by
  have hA_inj : Function.Injective (fun v : V => ((none : Option V), some v)) := by
    intro a b h; exact Option.some.inj (congrArg Prod.snd h)
  have hB_inj : Function.Injective (fun ((u, v) : V × V) => (some u, some v)) := by
    intro a b h
    exact Prod.ext (Option.some.inj (congrArg Prod.fst h)) (Option.some.inj (congrArg Prod.snd h))
  have hA : ((Finset.univ : Finset V).image (fun v : V => ((none : Option V), some v))).card = Fintype.card V :=
    (Finset.card_image_of_injective (Finset.univ : Finset V) hA_inj).trans Finset.card_univ
  have hB : (G.edges.image (fun ((u, v) : V × V) => (some u, some v))).card = G.edges.card :=
    Finset.card_image_of_injective G.edges hB_inj
  unfold johnsonAugmentedGraph
  rw [Finset.card_union_of_disjoint (johnsonAugmentedGraph_edges_disjoint G), hA, hB]

/-- The independent budget counts relaxation rounds and one Dijkstra call
per original vertex. It excludes the final negative-cycle scan. -/
noncomputable def johnsonCost (G : WeightedGraph V) : ℕ :=
  G.johnsonAugmentedGraph.bellmanFordWork +
    Fintype.card V * dijkstraWork (Fintype.card V) G.edges.card

/-- **Johnson work bound.**  In the binary-heap cost model, Johnson's algorithm
runs in {lit}`|V|·(|V| + |E|)·(log₂|V| + 2)`, i.e. {lit}`O(V² log V + V E log V)`. -/
theorem johnsonCost_eq (G : WeightedGraph V) :
    G.johnsonCost = Fintype.card V * (Fintype.card V + G.edges.card) * (Nat.log2 (Fintype.card V) + 2) := by
  unfold johnsonCost bellmanFordWork dijkstraWork
  rw [johnsonAugmentedGraph_edges_card]
  have hcard : Fintype.card (Option V) - 1 = Fintype.card V := by
    rw [Fintype.card_option]; simp
  rw [hcard]
  ring_nf

/-- **O(V² log V + V E log V) work.**  Since {lit}`log₂|V| + 2 ≤ 2·(log₂|V| + 1)`,
Johnson's work is at most {lit}`2·|V|·(|V| + |E|)·(log₂|V| + 1)`. -/
theorem johnsonCost_le (G : WeightedGraph V) :
    G.johnsonCost ≤ 2 * Fintype.card V * (Fintype.card V + G.edges.card) * (Nat.log2 (Fintype.card V) + 1) := by
  rw [johnsonCost_eq]
  calc
    Fintype.card V * (Fintype.card V + G.edges.card) * (Nat.log2 (Fintype.card V) + 2)
        ≤ Fintype.card V * (Fintype.card V + G.edges.card) * (2 * (Nat.log2 (Fintype.card V) + 1)) := by
          exact Nat.mul_le_mul_left _ (by omega)
    _ = 2 * Fintype.card V * (Fintype.card V + G.edges.card) * (Nat.log2 (Fintype.card V) + 1) := by ac_rfl


end WeightedGraph
end Chapter24
end CLRS
