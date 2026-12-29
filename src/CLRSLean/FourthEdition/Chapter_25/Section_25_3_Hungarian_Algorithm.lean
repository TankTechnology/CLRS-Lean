import Mathlib
import CLRSLean.FourthEdition.Chapter_25.Section_25_1_Maximum_Bipartite_Matching.S1_Matching_API
import CLRSLean.FourthEdition.Chapter_25.Section_25_1_Maximum_Bipartite_Matching.S2_Alternating_Paths

/-!
# 25.3. The Hungarian algorithm for the assignment problem

This section formalizes the **assignment problem** and its solution by the
Hungarian algorithm, following CLRS §25.3.  A set of persons must be assigned
to the same number of tasks, each assignment carrying a cost; we must find a
minimum-cost perfect assignment.  This is modeled as a minimum-weight perfect
matching in a complete bipartite graph with equal-sized partitions.

The main structural result is **duality via potentials**: a feasible potential
(pair of dual labels satisfying `y_l + y_r ≤ w(l, r)` on every edge) makes the
*equality graph* of tight edges the right place to look.  Lemma 25.8 states that
any perfect matching lying entirely in the equality graph is an optimal
assignment.  The Hungarian algorithm maintains a feasible potential and a
matching in the equality graph, and iteratively either augments the matching or
adjusts the potential until a perfect matching is found.

Main results:

- `Problem`: a complete bipartite graph with equal-sized partitions and real
  edge weights
- `Matching.Perfect`: a matching of size `G.L.card` (covering every vertex)
- `cost` / `Optimal`: total weight of a matching; optimal assignments
- `Feasible`: a potential is feasible when `y_l + y_r ≤ w(l, r)` on every edge
- `Tight` / `IsTightMatching`: tight edges and matchings in the equality graph
- `perfect_tight_optimal` (Lemma 25.8): a perfect matching in the equality
  graph of a feasible potential is an optimal assignment
- `HungarianTree`: the alternating tree of the algorithm (sets `S`, `T`, tree
  parents and ranks)
- `pathToLeft` / `augmentingPath`: the alternating path from the root to a tree
  vertex, and its extension to a free right vertex
- `potential_step`: raising `S` and lowering `T` by the minimum slack keeps the
  potential feasible and makes an edge from `S` to `R \ T` tight
- `exists_augment_of_tight_free`: a tight edge to a free right vertex yields an
  augmenting path, so the matching can be enlarged
- `growTree`: a tight edge to a matched right vertex grows the tree
- `augmentable_or_adjustable` (local progress): from any tree, either the
  matching augments or the potential can be adjusted so the tree grows, which
  is the termination engine of the algorithm
- `exists_augment_tight`: augmenting along a tight augmenting path keeps the
  enlarged matching in the equality graph, so the algorithm's matching stays
  tight across augmentations
- `innerLoop`: iterating local progress, the tree phase terminates with an
  augmentation (the tree grows, `T` is bounded by `R`)
- `exists_perfect_tight`: repeating the inner loop, the matching grows to a
  perfect matching still lying in the equality graph of a feasible potential
- `exists_optimal_via_algorithm`: a perfect matching in the equality graph is
  optimal (Lemma 25.8), so the terminating loop finds an optimal assignment
- `hungarian_constructs_optimal`: started from the empty matching and the
  initial feasible potential, the algorithm solves the assignment problem
- [Cached slack values and parents](CLRSLean/FourthEdition/Chapter_25/Section_25_3_Hungarian_Algorithm/Slack/)
- [Computed matching and dual certificate](CLRSLean/FourthEdition/Chapter_25/Section_25_3_Hungarian_Algorithm/Execution/)

Notation conventions used in this section:

- `P` : assignment problem
- `G` : the underlying complete bipartite graph
- `w` : the weight function on edges
- `y` : a potential (dual variable)
- `M` : a matching
- `L` / `R` : the two equal-sized partitions of `G`
-/

namespace CLRS

open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Chapter26

namespace Matching

/-- A matching is *perfect* when it covers every vertex; in a balanced
bipartite graph this is exactly having `G.L.card` edges. -/
def Perfect {G : BipartiteGraph V} (M : Matching V G) : Prop :=
  M.size = G.L.card

end Matching

end Chapter26

namespace Matchings

/-- Appending two vertices to an odd-length nonempty vertex list adds one
forward edge `(last, a)` and one backward edge `(b, a)`. -/
lemma altEdges_append_pair (p : List V) (hp : Odd p.length) (hne : p ≠ []) {a b : V} :
    (altEdges (p ++ [a, b])).1 = (altEdges p).1 ++ [(p.getLast hne, a)] ∧
    (altEdges (p ++ [a, b])).2 = (altEdges p).2 ++ [(b, a)] := by
  induction p using altEdges.induct with
  | case1 =>
      exact False.elim (hne rfl)
  | case2 x =>
      constructor <;> simp [altEdges]
  | case3 x y rest ih =>
      cases rest with
      | nil =>
          have hp' : Odd (2 : ℕ) := by simpa using hp
          norm_num at hp'
      | cons z zs =>
          have hrest_ne : z :: zs ≠ [] := by simp
          have hrest_odd : Odd (z :: zs).length := by
            rw [show (x :: y :: z :: zs).length = 2 + (z :: zs).length by simp; omega] at hp
            rcases hp with ⟨k, hk⟩
            refine ⟨k - 1, ?_⟩
            omega
          have ih' := ih hrest_odd hrest_ne
          have hgl : (x :: y :: z :: zs).getLast hne = (z :: zs).getLast hrest_ne := by
            simp [List.getLast_cons]
          constructor
          · change (x, y) :: (altEdges (z :: zs ++ [a, b])).1 =
              (x, y) :: ((altEdges (z :: zs)).1 ++ [((x :: y :: z :: zs).getLast hne, a)])
            rw [ih'.1, hgl]
          · change (z, y) :: (altEdges (z :: zs ++ [a, b])).2 =
              (z, y) :: ((altEdges (z :: zs)).2 ++ [(b, a)])
            rw [ih'.2]

/-- Appending a single vertex to an odd-length nonempty vertex list adds one
forward edge `(last, r)` and no backward edge. -/
lemma altEdges_append_single (p : List V) (hp : Odd p.length) (hne : p ≠ []) {r : V} :
    (altEdges (p ++ [r])).1 = (altEdges p).1 ++ [(p.getLast hne, r)] ∧
    (altEdges (p ++ [r])).2 = (altEdges p).2 := by
  induction p using altEdges.induct with
  | case1 =>
      exact False.elim (hne rfl)
  | case2 x =>
      constructor <;> simp [altEdges]
  | case3 x y rest ih =>
      cases rest with
      | nil =>
          have hp' : Odd (2 : ℕ) := by simpa using hp
          norm_num at hp'
      | cons z zs =>
          have hrest_ne : z :: zs ≠ [] := by simp
          have hrest_odd : Odd (z :: zs).length := by
            rw [show (x :: y :: z :: zs).length = 2 + (z :: zs).length by simp; omega] at hp
            rcases hp with ⟨k, hk⟩
            refine ⟨k - 1, ?_⟩
            omega
          have ih' := ih hrest_odd hrest_ne
          have hgl : (x :: y :: z :: zs).getLast hne = (z :: zs).getLast hrest_ne := by
            simp [List.getLast_cons]
          constructor
          · change (x, y) :: (altEdges (z :: zs ++ [r])).1 =
              (x, y) :: ((altEdges (z :: zs)).1 ++ [((x :: y :: z :: zs).getLast hne, r)])
            rw [ih'.1, hgl]
          · change (z, y) :: (altEdges (z :: zs ++ [r])).2 =
              (z, y) :: ((altEdges (z :: zs)).2)
            rw [ih'.2]

end Matchings

namespace AssignmentProblem

open Chapter26

/-- An instance of the assignment problem: a complete bipartite graph with
equal-sized partitions `L` and `R`, together with a real weight `w l r` on
every edge.  (CLRS §25.3.) -/
structure Problem (V : Type*) [Fintype V] [DecidableEq V] where
  G : BipartiteGraph V
  w : V → V → ℝ
  h_complete : ∀ l ∈ G.L, ∀ r ∈ G.R, (l, r) ∈ G.E
  h_eq_card : G.L.card = G.R.card

namespace Problem

/-- The total weight (cost) of a matching, summed over its edges. -/
def cost (P : Problem V) (M : Matching V P.G) : ℝ :=
  M.edges.sum fun e => P.w e.1 e.2

/-- A matching is an *optimal assignment* when it is perfect and no perfect
matching has strictly lower cost. -/
def Optimal (P : Problem V) (M : Matching V P.G) : Prop :=
  M.Perfect ∧ ∀ M' : Matching V P.G, M'.Perfect → P.cost M ≤ P.cost M'

/-- A *potential* is feasible when on every edge the sum of the endpoint
potentials is at most the edge weight.  (CLRS §25.3.) -/
def Feasible (P : Problem V) (y : V → ℝ) : Prop :=
  ∀ l ∈ P.G.L, ∀ r ∈ P.G.R, y l + y r ≤ P.w l r

/-- A tight edge with respect to a potential: feasibility is attained. -/
def Tight (P : Problem V) (y : V → ℝ) (l r : V) : Prop :=
  l ∈ P.G.L ∧ r ∈ P.G.R ∧ y l + y r = P.w l r

/-- A matching lies in the *equality graph* of a potential when every one of
its edges is tight. -/
def IsTightMatching (P : Problem V) (y : V → ℝ) (M : Matching V P.G) : Prop :=
  ∀ e ∈ M.edges, y e.1 + y e.2 = P.w e.1 e.2

/-- The *slack* of an edge with respect to a potential: how far the edge is
from being tight.  All slacks are nonnegative exactly when the potential is
feasible. -/
def slack (P : Problem V) (y : V → ℝ) (l r : V) : ℝ :=
  P.w l r - (y l + y r)

/-- The Hungarian potential adjustment: raise the potential on `S` by `δ` and
lower it on `T` by `δ`.  (CLRS §25.3.) -/
def adjustPotential (P : Problem V) (y : V → ℝ) (δ : ℝ) (S T : Finset V) : V → ℝ :=
  fun v => if v ∈ S then y v + δ else if v ∈ T then y v - δ else y v

/-- A right vertex cannot lie in `S` when `S` stays inside the left partition. -/
lemma not_mem_S_of_mem_R (P : Problem V) {S : Finset V} (hS : S ⊆ P.G.L) {r : V}
    (hr : r ∈ P.G.R) : r ∉ S := by
  intro hrS
  have hrL : r ∈ P.G.L := hS hrS
  have hboth : r ∈ P.G.L ∩ P.G.R := Finset.mem_inter.mpr ⟨hrL, hr⟩
  simpa [P.G.h_disjoint] using hboth

/-- A left vertex cannot lie in `T` when `T` stays inside the right partition. -/
lemma not_mem_T_of_mem_L (P : Problem V) {T : Finset V} (hT : T ⊆ P.G.R) {l : V}
    (hl : l ∈ P.G.L) : l ∉ T := by
  intro hlT
  have hrR : l ∈ P.G.R := hT hlT
  have hboth : l ∈ P.G.L ∩ P.G.R := Finset.mem_inter.mpr ⟨hl, hrR⟩
  simpa [P.G.h_disjoint] using hboth

/-- Raising potentials on `S` and lowering them on `T` by a nonnegative `δ`
that is no larger than the slack of every edge from `S` to outside `T`
preserves feasibility of the potential.  (CLRS §25.3, potential step.) -/
lemma adjust_preserves_feasible (P : Problem V) {y : V → ℝ} {δ : ℝ} {S T : Finset V}
    (hy : P.Feasible y) (hδ_nonneg : 0 ≤ δ) (hS : S ⊆ P.G.L) (hT : T ⊆ P.G.R)
    (hδ : ∀ l ∈ S, ∀ r, r ∈ P.G.R → r ∉ T → δ ≤ P.slack y l r) :
    P.Feasible (P.adjustPotential y δ S T) := by
  intro l hl r hr
  have hrS : r ∉ S := P.not_mem_S_of_mem_R hS hr
  have hlT : l ∉ T := P.not_mem_T_of_mem_L hT hl
  by_cases hlS : l ∈ S
  · by_cases hrT : r ∈ T
    · simp [adjustPotential, hlS, hrT, hrS]
      linarith [hy l hl r hr]
    · have hδ' : δ ≤ P.w l r - (y l + y r) := hδ l hlS r hr hrT
      simp [adjustPotential, hlS, hrT, hrS]
      linarith
  · by_cases hrT : r ∈ T
    · simp [adjustPotential, hlS, hrT, hlT, hrS]
      linarith [hy l hl r hr, hδ_nonneg]
    · simp [adjustPotential, hlS, hrT, hlT, hrS]
      exact hy l hl r hr

/-- An edge of a matching whose endpoints are adjusted in lockstep (an endpoint
lies in `S` iff the other lies in `T`) stays tight under the adjusted
potential, so the matching remains in the equality graph. -/
lemma adjust_preserves_tight_of_matching (P : Problem V) {y : V → ℝ} {δ : ℝ} {S T : Finset V}
    {M : Matching V P.G} (hTight : P.IsTightMatching y M)
    (hS : S ⊆ P.G.L) (hT : T ⊆ P.G.R)
    (hlock : ∀ e ∈ M.edges, (e.1 ∈ S ↔ e.2 ∈ T)) :
    P.IsTightMatching (P.adjustPotential y δ S T) M := by
  intro e he
  have heq : y e.1 + y e.2 = P.w e.1 e.2 := hTight e he
  rw [← heq]
  have hlock' : e.1 ∈ S ↔ e.2 ∈ T := hlock e he
  have he1_notT : e.1 ∉ T := P.not_mem_T_of_mem_L hT (M.left_mem_L he)
  have he2_notS : e.2 ∉ S := P.not_mem_S_of_mem_R hS (M.right_mem_R he)
  by_cases heS : e.1 ∈ S
  · have heT : e.2 ∈ T := hlock'.mp heS
    simp [adjustPotential, heS, heT, he2_notS]
  · have heT' : e.2 ∉ T := by
      intro hT2
      exact heS (hlock'.mpr hT2)
    simp [adjustPotential, heS, heT', he1_notT, he2_notS]

/-- If `δ` is attained as the slack of an edge from `S` to outside `T`, then
that edge becomes tight under the adjusted potential: the equality graph gains
an edge. -/
lemma adjust_creates_tight_edge (P : Problem V) {y : V → ℝ} {δ : ℝ} {S T : Finset V}
    (hS : S ⊆ P.G.L) (hT : T ⊆ P.G.R)
    (hδ_att : ∃ l ∈ S, ∃ r, r ∈ P.G.R ∧ r ∉ T ∧ P.slack y l r = δ) :
    ∃ l ∈ S, ∃ r, r ∈ P.G.R ∧ r ∉ T ∧ P.Tight (P.adjustPotential y δ S T) l r := by
  rcases hδ_att with ⟨l, hlS, r, hrR, hrT, hslack⟩
  have hl : l ∈ P.G.L := hS hlS
  refine ⟨l, hlS, r, hrR, hrT, ⟨hl, hrR, ?_⟩⟩
  have hrS : r ∉ S := P.not_mem_S_of_mem_R hS hrR
  simp [adjustPotential, hlS, hrT, hrS]
  unfold slack at hslack
  linarith

end Problem

/-- Summing a function over the left endpoints of a matching equals summing it
over the matching edges, because left endpoints are distinct. -/
lemma sum_fst_image (M : Matching V G) (y : V → ℝ) :
    M.matchedLeft.sum y = M.edges.sum fun e => y e.1 := by
  unfold Matching.matchedLeft
  rw [Finset.sum_image]
  intro e₁ he₁ e₂ he₂ h
  exact Prod.ext h (M.h_unique_left e₁.1 e₁.2 e₂.2 he₁ (by simpa [h] using he₂))

/-- Summing a function over the right endpoints of a matching equals summing it
over the matching edges, because right endpoints are distinct. -/
lemma sum_snd_image (M : Matching V G) (y : V → ℝ) :
    M.matchedRight.sum y = M.edges.sum fun e => y e.2 := by
  unfold Matching.matchedRight
  rw [Finset.sum_image]
  intro e₁ he₁ e₂ he₂ h
  exact Prod.ext (M.h_unique_right e₁.1 e₂.1 e₁.2 he₁ (by simpa [h] using he₂)) h

/-- A perfect matching matches every left vertex. -/
lemma perfect_matchedLeft_eq (M : Matching V G) (hP : M.Perfect) :
    M.matchedLeft = G.L := by
  apply Finset.eq_of_subset_of_card_le
  · intro l hl
    rw [M.mem_matchedLeft_iff l] at hl
    exact M.mem_L_of_isMatchedLeft hl
  · change M.size = G.L.card at hP
    rw [← hP, M.matchedLeft_card]

/-- In a balanced bipartite graph, a perfect matching matches every right
vertex. -/
lemma perfect_matchedRight_eq (P : Problem V) (M : Matching V P.G) (hP : M.Perfect) :
    M.matchedRight = P.G.R := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    rw [M.mem_matchedRight_iff r] at hr
    exact M.mem_R_of_isMatchedRight hr
  · change M.size = P.G.L.card at hP
    rw [M.matchedRight_card, hP, P.h_eq_card]

/-- For a perfect matching, the sum of endpoint potentials over its edges
splits into the sum over `L` plus the sum over `R`. -/
lemma perfect_potential_sum_eq (P : Problem V) (M : Matching V P.G) (hP : M.Perfect)
    (y : V → ℝ) :
    M.edges.sum (fun e => y e.1 + y e.2) = (P.G.L.sum y) + (P.G.R.sum y) := by
  rw [Finset.sum_add_distrib]
  rw [← sum_fst_image, ← sum_snd_image]
  rw [perfect_matchedLeft_eq M hP, perfect_matchedRight_eq P M hP]

/-- The cost of any perfect matching is at least the sum of a feasible
potential over all vertices. -/
lemma feasible_cost_lower_bound (P : Problem V) {y : V → ℝ} (hy : P.Feasible y)
    (M : Matching V P.G) (hP : M.Perfect) :
    (P.G.L.sum y) + (P.G.R.sum y) ≤ P.cost M := by
  calc
    (P.G.L.sum y) + (P.G.R.sum y) = M.edges.sum (fun e => y e.1 + y e.2) := by
      exact (perfect_potential_sum_eq P M hP y).symm
    _ ≤ M.edges.sum (fun e => P.w e.1 e.2) := by
      apply Finset.sum_le_sum
      intro e he
      exact hy e.1 (M.left_mem_L (by simpa using he)) e.2 (M.right_mem_R (by simpa using he))
    _ = P.cost M := by rfl

/--
**Theorem (dual optimality, CLRS Lemma 25.8).**  Let `y` be a feasible
potential.  If `M` is a perfect matching that lies entirely in the equality
graph of `y`, then `M` is an optimal assignment.
-/
theorem perfect_tight_optimal (P : Problem V) {y : V → ℝ} (hy : P.Feasible y)
    (M : Matching V P.G) (hP : M.Perfect) (hT : P.IsTightMatching y M) :
    P.Optimal M := by
  exact ⟨hP, by
    intro M' hM'
    have hsum : (P.G.L.sum y) + (P.G.R.sum y) = P.cost M := by
      calc
        (P.G.L.sum y) + (P.G.R.sum y) = M.edges.sum (fun e => y e.1 + y e.2) := by
          exact (perfect_potential_sum_eq P M hP y).symm
        _ = M.edges.sum (fun e => P.w e.1 e.2) := by
          apply Finset.sum_congr rfl
          intro e he
          exact hT e he
        _ = P.cost M := by rfl
    have hlow : (P.G.L.sum y) + (P.G.R.sum y) ≤ P.cost M' :=
      feasible_cost_lower_bound P hy M' hM'
    simpa [hsum] using hlow⟩

namespace Problem

/-- The type of matchings of a finite bipartite graph is finite, because a
matching is determined by its edge set. -/
noncomputable instance instFintypeMatching (P : Problem V) : Fintype (Matching V P.G) := by
  classical
  exact Fintype.ofInjective Matching.edges (by
    intro M N h
    cases M
    cases N
    simp [Matching.edges] at h
    subst h
    congr)

/-- Since `L` and `R` have equal cardinality, there is a bijection between
them.  This is the pairing that makes a perfect matching explicit. -/
noncomputable def L_eq_R (P : Problem V) : {x : V // x ∈ P.G.L} ≃ {x : V // x ∈ P.G.R} := by
  classical
  let eL := Fintype.equivFin (α := {x : V // x ∈ P.G.L})
  let eR := Fintype.equivFin (α := {x : V // x ∈ P.G.R})
  let hc : Fintype.card {x : V // x ∈ P.G.L} = Fintype.card {x : V // x ∈ P.G.R} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [show (Finset.univ.filter (fun x : V => x ∈ P.G.L)) = P.G.L by ext x; simp]
    rw [show (Finset.univ.filter (fun x : V => x ∈ P.G.R)) = P.G.R by ext x; simp]
    exact P.h_eq_card
  exact (eL.trans (Equiv.cast (congrArg Fin hc))).trans eR.symm

/-- A perfect matching obtained by pairing the elements of `L` with the
elements of `R` through the bijection `L_eq_R`.  Existence of a perfect
matching in a complete balanced bipartite graph. -/
noncomputable def perfectMatching (P : Problem V) : Matching V P.G where
  edges := Finset.univ.image (fun l : {x : V // x ∈ P.G.L} => (l.1, (P.L_eq_R l).1))
  h_subset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
    exact P.h_complete l.1 l.2 (P.L_eq_R l).1 (P.L_eq_R l).2
  h_unique_left := by
    intro l r₁ r₂ h₁ h₂
    rw [Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨a₁, ha₁, hf₁⟩
    rcases h₂ with ⟨a₂, ha₂, hf₂⟩
    have ha1 : a₁.1 = l := by simpa using (congrArg Prod.fst hf₁)
    have ha2 : a₂.1 = l := by simpa using (congrArg Prod.fst hf₂)
    have heq : a₁ = a₂ := Subtype.ext (ha1.trans ha2.symm)
    have hs1 : (P.L_eq_R a₁).1 = r₁ := by simpa using (congrArg Prod.snd hf₁)
    have hs2 : (P.L_eq_R a₂).1 = r₂ := by simpa using (congrArg Prod.snd hf₂)
    rw [← hs1, ← hs2]
    rw [heq]
  h_unique_right := by
    intro l₁ l₂ r h₁ h₂
    rw [Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨a₁, ha₁, hf₁⟩
    rcases h₂ with ⟨a₂, ha₂, hf₂⟩
    have hl1 : a₁.1 = l₁ := by simpa using (congrArg Prod.fst hf₁)
    have hl2 : a₂.1 = l₂ := by simpa using (congrArg Prod.fst hf₂)
    have hs1 : (P.L_eq_R a₁).1 = r := by simpa using (congrArg Prod.snd hf₁)
    have hs2 : (P.L_eq_R a₂).1 = r := by simpa using (congrArg Prod.snd hf₂)
    have hRval : (P.L_eq_R a₁).1 = (P.L_eq_R a₂).1 := by
      rw [hs1, hs2]
    have hRsub : P.L_eq_R a₁ = P.L_eq_R a₂ := Subtype.ext hRval
    have haeq : a₁ = a₂ := (Equiv.injective (P.L_eq_R)) hRsub
    rw [← hl1, ← hl2]
    exact congrArg Subtype.val haeq

/-- The constructed matching is perfect. -/
theorem perfectMatching_perfect (P : Problem V) : (P.perfectMatching).Perfect := by
  classical
  simp [Matching.Perfect, Matching.size, perfectMatching]
  have hinj : Function.Injective (fun l : {x : V // x ∈ P.G.L} => (l.1, (P.L_eq_R l).1)) := by
    intro a b h
    exact Subtype.ext (by simpa using (congrArg Prod.fst h))
  rw [Finset.card_image_of_injective (s := P.G.L.attach)
    (f := fun l : {x : V // x ∈ P.G.L} => (l.1, (P.L_eq_R l).1)) hinj]
  simp

/-- A perfect matching exists in a complete balanced bipartite graph. -/
theorem exists_perfect_matching (P : Problem V) : ∃ M : Matching V P.G, M.Perfect :=
  ⟨P.perfectMatching, P.perfectMatching_perfect⟩

/-- An optimal assignment exists.  The finite set of perfect matchings is
nonempty, and the cost function attains its minimum on it. -/
theorem exists_optimal_assignment (P : Problem V) : ∃ M : Matching V P.G, P.Optimal M := by
  classical
  let ms : Finset (Matching V P.G) := Finset.univ.filter (fun M => M.Perfect)
  have hne : ms.Nonempty := by
    refine ⟨P.perfectMatching, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.perfectMatching_perfect⟩
  let costs : Finset ℝ := ms.image (fun M => P.cost M)
  have hcosts_ne : costs.Nonempty := Finset.image_nonempty.mpr hne
  let c : ℝ := costs.min' hcosts_ne
  have hc_mem : c ∈ costs := Finset.min'_mem costs hcosts_ne
  rcases Finset.mem_image.mp hc_mem with ⟨M, hM, hcost⟩
  refine ⟨M, ?_⟩
  have hMperf : M.Perfect := (Finset.mem_filter.mp hM).2
  refine ⟨hMperf, ?_⟩
  intro M' hM'perf
  have hM'mem : M' ∈ ms := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'perf⟩
  have hM'cost : P.cost M' ∈ costs := Finset.mem_image.mpr ⟨M', hM'mem, rfl⟩
  have hle : c ≤ P.cost M' := by
    simpa [c] using (Finset.min'_le costs (P.cost M') hM'cost)
  rw [← hcost] at hle
  exact hle

/-! ## The Hungarian algorithm -/

/--
The **alternating tree** of the Hungarian algorithm (CLRS §25.3): the sets
`S ⊆ L` and `T ⊆ R` reachable from a free root `u` through alternating paths
in the equality graph of a feasible potential `y`, together with the tree
edge that reaches each right vertex.

The matching restricts to a bijection between `T` and `S∖{u}`: every right
vertex of the tree is matched to a left vertex in `S`, and every non-root
left vertex is matched to a right vertex in `T`.  `treeParent r` is the left
vertex whose tight edge `(treeParent r, r)` introduced `r` into the tree;
`rank` strictly decreases toward the root along tree edges, which makes the
augmenting path and the termination arguments well-founded.
-/
structure HungarianTree (P : Problem V) (y : V → ℝ) (M : Matching V P.G) where
  u : V
  S : Finset V
  T : Finset V
  /-- `S` stays inside the left partition. -/
  hS_subset : S ⊆ P.G.L
  /-- `T` stays inside the right partition. -/
  hT_subset : T ⊆ P.G.R
  /-- The root `u` lies in `S`. -/
  hu_mem : u ∈ S
  /-- The root `u` is unmatched by `M`. -/
  hu_free : M.IsUnmatchedLeft u
  /-- Every right vertex of the tree is matched. -/
  hT_matched : ∀ r ∈ T, r ∈ M.matchedRight
  /-- The matched partner of a right tree vertex lies in `S`, off the root. -/
  hpartner_in_S : ∀ r ∈ T, ∀ l, (l, r) ∈ M.edges → l ∈ S ∧ l ≠ u
  /-- Every non-root left vertex of the tree is matched. -/
  hleft_matched : ∀ l ∈ S, l ≠ u → l ∈ M.matchedLeft
  /-- The matched partner of a non-root left vertex lies in `T`. -/
  hpartner_in_T : ∀ l ∈ S, l ≠ u → ∀ r, (l, r) ∈ M.edges → r ∈ T
  /-- The tight non-matching tree edge that reaches each right vertex. -/
  treeParent : V → V
  /-- `treeParent r` lies in `S`. -/
  htree_parent_mem : ∀ r ∈ T, treeParent r ∈ S
  /-- The tree edge reaching `r` is tight. -/
  htree_tight : ∀ r ∈ T, P.Tight y (treeParent r) r
  /-- Tree edges are not matching edges. -/
  htree_not_matching : ∀ r ∈ T, (treeParent r, r) ∉ M.edges
  /-- `rank` measures the distance from `u`. -/
  rank : V → ℕ
  /-- The root has rank `0`. -/
  hrank_u : rank u = 0
  /-- Ranks strictly decrease toward the root along tree edges. -/
  hrank_lt : ∀ r ∈ T, rank (treeParent r) < rank r
  /-- A right vertex and its matched partner share a rank. -/
  hrank_match : ∀ r ∈ T, ∀ l, (l, r) ∈ M.edges → rank l = rank r

/-- The left set of a tree is nonempty (it contains the root). -/
lemma tree_S_nonempty {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) : tree.S.Nonempty :=
  ⟨tree.u, tree.hu_mem⟩

/-- The partner lookup searches a finite domain with exactly one valid result. -/
private lemma matchedPartner_unique {P : Problem V} (M : Matching V P.G) {r : V}
    (hr : r ∈ M.matchedRight) : ∃! l, (l,r) ∈ M.edges := by
  obtain ⟨l, hl⟩ := (M.mem_matchedRight_iff r).mp hr
  exact ⟨l, hl, fun l' hl' => M.h_unique_right l' l r hl' hl⟩

/-- The matched partner of a matched right vertex. -/
noncomputable def matchedPartner {P : Problem V} (M : Matching V P.G) {r : V}
    (hr : r ∈ M.matchedRight) : V :=
  Fintype.choose _ (matchedPartner_unique M hr)

/-- The matched partner is indeed matched to the right vertex. -/
lemma matchedPartner_mem {P : Problem V} (M : Matching V P.G) {r : V}
    (hr : r ∈ M.matchedRight) : (matchedPartner M hr, r) ∈ M.edges :=
  Fintype.choose_spec _ (matchedPartner_unique M hr)

/-- A tight edge from `S` to a right vertex outside `T` is never a matching
edge: every matching edge leaving `S` ends inside `T`. -/
lemma tight_edge_not_matching {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) {l r : V}
    (hl : l ∈ tree.S) (hrR : r ∈ P.G.R) (hnotT : r ∉ tree.T) (ht : P.Tight y l r) :
    (l, r) ∉ M.edges := by
  intro hlr
  by_cases hlu : l = tree.u
  · subst l
    exact tree.hu_free r hlr
  · have hlmat : l ∈ M.matchedLeft := tree.hleft_matched l hl hlu
    rcases (M.mem_matchedLeft_iff l).mp hlmat with ⟨r', hlr'⟩
    have hr'T : r' ∈ tree.T := tree.hpartner_in_T l hl hlu r' hlr'
    have : r = r' := M.h_unique_left l r r' hlr hlr'
    exact hnotT (this ▸ hr'T)

/-- A tight edge whose left endpoint is raised and whose right endpoint is
lowered by the same amount stays tight: the sum `y_l + y_r` is unchanged. -/
lemma adjust_preserves_tight_of_Tree (P : Problem V) {y : V → ℝ} {δ : ℝ} {S T : Finset V}
    (hS : S ⊆ P.G.L) (hT : T ⊆ P.G.R) {l r : V} (hl : l ∈ S) (hr : r ∈ T)
    (ht : P.Tight y l r) : P.Tight (P.adjustPotential y δ S T) l r := by
  have hlT : l ∉ T := P.not_mem_T_of_mem_L hT (hS hl)
  have hrS : r ∉ S := P.not_mem_S_of_mem_R hS (hT hr)
  rcases ht with ⟨hlL, hrR, htight⟩
  refine ⟨hlL, hrR, ?_⟩
  simp [adjustPotential, hl, hr, hrS]
  linarith

/-- The matching is injective from `T` into `S∖{u}`, so `T` has at most
`|S| − 1` elements. -/
lemma tree_T_le {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) : tree.T.card ≤ tree.S.card - 1 := by
  let f : {x : V // x ∈ tree.T} → V :=
    fun r => matchedPartner M (tree.hT_matched r.1 r.2)
  have hinj : Function.Injective f := by
    intro r₁ r₂ h
    have h₁ : (matchedPartner M (tree.hT_matched r₁.1 r₁.2), r₁.1) ∈ M.edges :=
      matchedPartner_mem M (tree.hT_matched r₁.1 r₁.2)
    have h₂ : (matchedPartner M (tree.hT_matched r₂.1 r₂.2), r₂.1) ∈ M.edges :=
      matchedPartner_mem M (tree.hT_matched r₂.1 r₂.2)
    have hlt : r₁.1 = r₂.1 := by
      -- `h` identifies the two matched partners; rewrite the partner of `r₂`
      -- to that of `r₁` in the second edge, then use left-uniqueness.
      unfold f at h
      rw [h.symm] at h₂
      exact M.h_unique_left (matchedPartner M (tree.hT_matched r₁.1 r₁.2)) r₁.1 r₂.1 h₁ h₂
    exact Subtype.ext hlt
  have himg : tree.T.attach.image f ⊆ tree.S.erase tree.u := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨r, hr, hfr⟩
    have hpart : f r ∈ tree.S ∧ f r ≠ tree.u :=
      tree.hpartner_in_S r.1 r.2 (matchedPartner M (tree.hT_matched r.1 r.2))
        (matchedPartner_mem M (tree.hT_matched r.1 r.2))
    rw [hfr] at hpart
    exact Finset.mem_erase.mpr ⟨hpart.2, hpart.1⟩
  have hcard : tree.T.attach.card ≤ (tree.S.erase tree.u).card := by
    calc
      tree.T.attach.card = (tree.T.attach.image f).card := by
        exact (Finset.card_image_of_injective tree.T.attach hinj).symm
      _ ≤ (tree.S.erase tree.u).card := Finset.card_le_card himg
  rwa [Finset.card_attach, Finset.card_erase_of_mem tree.hu_mem] at hcard

/-- Some right vertex lies outside the tree, so the slack minimum is taken
over a nonempty set of edges. -/
lemma tree_R_diff_T_nonempty {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) : (P.G.R \ tree.T).Nonempty := by
  have huL : tree.u ∈ P.G.L := tree.hS_subset tree.hu_mem
  have hRpos : 0 < P.G.R.card := by
    rw [← P.h_eq_card]
    exact Finset.card_pos.mpr ⟨tree.u, huL⟩
  have hT : tree.T.card < P.G.R.card := by
    have h1 : tree.T.card ≤ tree.S.card - 1 := tree_T_le tree
    have h2 : tree.S.card - 1 ≤ P.G.L.card - 1 := by
      have hSL : tree.S.card ≤ P.G.L.card := Finset.card_le_card tree.hS_subset
      omega
    have h3 : P.G.L.card - 1 ≤ P.G.R.card - 1 := by rw [P.h_eq_card]
    omega
  have hsub : tree.T ⊆ P.G.R := tree.hT_subset
  have hpos : 0 < (P.G.R \ tree.T).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  exact Finset.card_pos.mp hpos

/-- The minimum slack over the edges from `S` to `R \ T`.  This is the
potential adjustment `δ` of the Hungarian algorithm (CLRS §25.3). -/
noncomputable def slackMin (P : Problem V) (y : V → ℝ) (S T : Finset V)
    (hS : S.Nonempty) (hT : (P.G.R \ T).Nonempty) : ℝ :=
  ((S.product (P.G.R \ T)).image (fun e : V × V => P.slack y e.1 e.2)).min' (by
    exact Finset.image_nonempty.mpr (Finset.Nonempty.product hS hT))

/-- The minimum slack over `S × (R \ T)` is attained by some edge. -/
lemma slackMin_mem (P : Problem V) (y : V → ℝ) (S T : Finset V)
    (hS : S.Nonempty) (hT : (P.G.R \ T).Nonempty) :
    ∃ e ∈ S.product (P.G.R \ T), P.slack y e.1 e.2 = P.slackMin y S T hS hT := by
  unfold slackMin
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

/-- The minimum slack over `S × (R \ T)` is nonnegative when the potential is
feasible: every slack is nonnegative. -/
lemma slackMin_nonneg (P : Problem V) {y : V → ℝ} (hy : P.Feasible y)
    (S T : Finset V) (hSL : S ⊆ P.G.L) (hTR : T ⊆ P.G.R)
    (hS : S.Nonempty) (hT : (P.G.R \ T).Nonempty) :
    0 ≤ P.slackMin y S T hS hT := by
  rcases P.slackMin_mem y S T hS hT with ⟨e, he, hmin⟩
  have heS : e.1 ∈ S := (Finset.mem_product.mp he).1
  have heRT : e.2 ∈ P.G.R \ T := (Finset.mem_product.mp he).2
  have heR : e.2 ∈ P.G.R := (Finset.mem_sdiff.mp heRT).1
  have heL : e.1 ∈ P.G.L := hSL heS
  have hle : y e.1 + y e.2 ≤ P.w e.1 e.2 := hy e.1 heL e.2 heR
  have h : 0 ≤ P.slack y e.1 e.2 := by
    unfold slack
    linarith
  rwa [← hmin]

/-- The potential-adjustment step of the Hungarian algorithm: with `δ` the
minimum slack over the edges from `S` to `R \ T`, raising `S` and lowering `T`
by `δ` keeps the potential feasible and makes at least one edge from `S` to
`R \ T` tight, so the equality graph gains an edge.  (CLRS §25.3, potential
step.) -/
lemma potential_step (P : Problem V) {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (hy : P.Feasible y) :
    let δ := P.slackMin y tree.S tree.T (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree)
    P.Feasible (P.adjustPotential y δ tree.S tree.T) ∧
    ∃ l ∈ tree.S, ∃ r, r ∈ P.G.R ∧ r ∉ tree.T ∧
      P.Tight (P.adjustPotential y δ tree.S tree.T) l r := by
  let δ := P.slackMin y tree.S tree.T (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree)
  have hδ_nonneg : 0 ≤ δ :=
    P.slackMin_nonneg hy tree.S tree.T tree.hS_subset tree.hT_subset
      (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree)
  have hδ_le : ∀ l ∈ tree.S, ∀ r, r ∈ P.G.R → r ∉ tree.T → δ ≤ P.slack y l r := by
    intro l hl r hrR hrT
    have hmem : P.slack y l r ∈
        (tree.S.product (P.G.R \ tree.T)).image (fun e : V × V => P.slack y e.1 e.2) := by
      exact Finset.mem_image.mpr
        ⟨(l, r), Finset.mem_product.mpr ⟨hl, Finset.mem_sdiff.mpr ⟨hrR, hrT⟩⟩, rfl⟩
    change P.slackMin y tree.S tree.T (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree) ≤
      P.slack y l r
    exact Finset.min'_le _ _ hmem
  have hfeas : P.Feasible (P.adjustPotential y δ tree.S tree.T) :=
    P.adjust_preserves_feasible hy hδ_nonneg tree.hS_subset tree.hT_subset hδ_le
  rcases P.slackMin_mem y tree.S tree.T (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree)
    with ⟨e, he, hmin⟩
  have heS : e.1 ∈ tree.S := (Finset.mem_product.mp he).1
  have heRT : e.2 ∈ P.G.R \ tree.T := (Finset.mem_product.mp he).2
  have heR : e.2 ∈ P.G.R := (Finset.mem_sdiff.mp heRT).1
  have heNotT : e.2 ∉ tree.T := (Finset.mem_sdiff.mp heRT).2
  have hslack : P.slack y e.1 e.2 = δ := by
    simpa [δ] using hmin
  exact ⟨hfeas, P.adjust_creates_tight_edge tree.hS_subset tree.hT_subset
    ⟨e.1, heS, e.2, heR, heNotT, hslack⟩⟩

private lemma leftPartner_unique {P : Problem V} (M : Matching V P.G) {l : V}
    (hl : l ∈ M.matchedLeft) : ∃! r, (l,r) ∈ M.edges := by
  obtain ⟨r, hr⟩ := (M.mem_matchedLeft_iff l).mp hl
  exact ⟨r, hr, fun r' hr' => M.h_unique_left l r' r hr' hr⟩

/-- The matched partner (on the right) of a matched left vertex. -/
noncomputable def leftPartner {P : Problem V} (M : Matching V P.G) {l : V}
    (hl : l ∈ M.matchedLeft) : V :=
  Fintype.choose _ (leftPartner_unique M hl)

/-- The left partner is indeed matched to the left vertex. -/
lemma leftPartner_mem {P : Problem V} (M : Matching V P.G) {l : V}
    (hl : l ∈ M.matchedLeft) : (l, leftPartner M hl) ∈ M.edges :=
  Fintype.choose_spec _ (leftPartner_unique M hl)

/-- The alternating path in `tree` from the free root `u` to the left vertex
`l ∈ S`: alternating tree edges `(treeParent r, r)` and matching edges
`(l, r)`.  The recursion is well-founded on `rank`, which strictly decreases
toward the root along tree edges. -/
noncomputable def pathToLeft {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (l : V) (hl : l ∈ tree.S) : List V :=
  if hlu : l = tree.u then [tree.u]
  else
    let r := leftPartner M (tree.hleft_matched l hl hlu)
    let hrT : r ∈ tree.T :=
      tree.hpartner_in_T l hl hlu r (leftPartner_mem M (tree.hleft_matched l hl hlu))
    pathToLeft tree (tree.treeParent r) (tree.htree_parent_mem r hrT) ++ [r, l]
termination_by tree.rank l
decreasing_by
  have hlt : tree.rank (tree.treeParent r) < tree.rank r := tree.hrank_lt r hrT
  have heq : tree.rank r = tree.rank l :=
    (tree.hrank_match r hrT l (leftPartner_mem M (tree.hleft_matched l hl hlu))).symm
  rw [heq] at hlt
  exact hlt

/-- The full correctness invariant of `pathToLeft`: the alternating path from
the root `u` to `l` is nonempty, odd-length, vertex-simple, starts at `u`, ends
at `l`, stays inside `S ∪ T`, has rank bounded by the endpoint's rank, and its
forward edges are tight tree edges `(treeParent r, r)` while its backward edges
are matching edges. -/
def PathProps (P : Problem V) {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (l : V) (hl : l ∈ tree.S) : Prop :=
  let p := pathToLeft tree l hl
  p ≠ [] ∧
  (∀ h : p ≠ [], p.head h = tree.u) ∧
  (∀ h : p ≠ [], p.getLast h = l) ∧
  Odd p.length ∧
  p.Nodup ∧
  (∀ v ∈ p, v ∈ tree.S ∨ v ∈ tree.T) ∧
  (∀ v ∈ p, v ∈ tree.S → tree.rank v ≤ tree.rank l) ∧
  (∀ v ∈ p, v ∈ tree.T → tree.rank v ≤ tree.rank l) ∧
  (∀ e ∈ (Matchings.altEdges p).1, e.2 ∈ tree.T ∧ tree.treeParent e.2 = e.1 ∧ e ∉ M.edges) ∧
  (∀ e ∈ (Matchings.altEdges p).2, e ∈ M.edges)

/-- The recursive-step equation of `pathToLeft` for a non-root vertex. -/
lemma pathToLeft_eq {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) {l : V} (hl : l ∈ tree.S) (hlu : l ≠ tree.u) :
    pathToLeft tree l hl =
      pathToLeft tree (tree.treeParent (leftPartner M (tree.hleft_matched l hl hlu)))
        (tree.htree_parent_mem (leftPartner M (tree.hleft_matched l hl hlu))
          (tree.hpartner_in_T l hl hlu (leftPartner M (tree.hleft_matched l hl hlu))
            (leftPartner_mem M (tree.hleft_matched l hl hlu)))) ++
        [leftPartner M (tree.hleft_matched l hl hlu), l] := by
  rw [pathToLeft]
  simp [hlu]

/-- Every `pathToLeft` path satisfies `PathProps`. -/
lemma pathToLeft_props (P : Problem V) {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (l : V) (hl : l ∈ tree.S) :
    PathProps P tree l hl := by
  have hmain : ∀ n : ℕ, ∀ (l : V) (hl : l ∈ tree.S), tree.rank l = n → PathProps P tree l hl := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro l hl hrank
        by_cases hlu : l = tree.u
        · subst l
          have hu_notT : tree.u ∉ tree.T :=
            P.not_mem_T_of_mem_L tree.hT_subset (tree.hS_subset tree.hu_mem)
          have hp : pathToLeft tree tree.u hl = [tree.u] := by simp [pathToLeft]
          simp [PathProps, hp]
          refine ⟨Or.inl hl, ?_, ?_⟩
          · intro a b hab
            simp [Matchings.altEdges] at hab
          · intro a b hab
            simp [Matchings.altEdges] at hab
        · let r : V := leftPartner M (tree.hleft_matched l hl hlu)
          let hrT : r ∈ tree.T :=
            tree.hpartner_in_T l hl hlu r (leftPartner_mem M (tree.hleft_matched l hl hlu))
          have heq_r_l : tree.rank l = tree.rank r :=
            tree.hrank_match r hrT l (leftPartner_mem M (tree.hleft_matched l hl hlu))
          have hrank_tp : tree.rank (tree.treeParent r) < tree.rank l := by
            rw [heq_r_l]
            exact tree.hrank_lt r hrT
          have hp_eq : pathToLeft tree l hl =
              pathToLeft tree (tree.treeParent r) (tree.htree_parent_mem r hrT) ++ [r, l] := by
            dsimp [r]
            exact pathToLeft_eq tree hl hlu
          have hrank_tp_lt_n : tree.rank (tree.treeParent r) < n := by
            rw [← hrank]
            exact hrank_tp
          have hprops_tp : PathProps P tree (tree.treeParent r) (tree.htree_parent_mem r hrT) := by
            exact ih (tree.rank (tree.treeParent r)) hrank_tp_lt_n (tree.treeParent r)
              (tree.htree_parent_mem r hrT) rfl
          rcases hprops_tp with
            ⟨a_ne, a_head, a_last, a_odd, a_nodup, a_mem, a_rankS, a_rankT, a_fwd, a_bwd⟩
          have hr_ne_l : r ≠ l := by
            intro h
            have hrS : r ∈ tree.S := h ▸ hl
            exact P.not_mem_S_of_mem_R tree.hS_subset (tree.hT_subset hrT) hrS
          have hr_notT_l : l ∉ tree.T :=
            P.not_mem_T_of_mem_L tree.hT_subset (tree.hS_subset hl)
          have hrS_contra : r ∉ tree.S :=
            P.not_mem_S_of_mem_R tree.hS_subset (tree.hT_subset hrT)
          unfold PathProps
          dsimp
          rw [hp_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp
          · intro h
            rw [List.head_append_of_ne_nil (w₁ := h) a_ne]
            exact a_head a_ne
          · intro h
            rw [List.getLast_append_of_right_ne_nil (pathToLeft tree (tree.treeParent r) (tree.htree_parent_mem r hrT)) [r, l] (by simp)]
            simp
          · rw [List.length_append]
            simp
            rcases a_odd with ⟨k, hk⟩
            rw [hk]
            refine ⟨k + 1, ?_⟩
            ring
          · rw [List.nodup_append]
            refine ⟨a_nodup, ?_, ?_⟩
            · simp [hr_ne_l]
            · intro v hv b hb
              simp at hb
              rcases hb with hb | hb
              · subst b
                intro hvr
                have hle := a_rankT r (by simpa [hvr] using hv) hrT
                have hlt := tree.hrank_lt r hrT
                omega
              · subst b
                intro hvl
                have hle := a_rankS l (by simpa [hvl] using hv) hl
                have hlt := hrank_tp
                omega
          · intro v hv
            simp at hv
            rcases hv with hv | hvrl
            · exact a_mem v hv
            · rcases hvrl with hvr | hvl
              · subst v
                exact Or.inr hrT
              · subst v
                exact Or.inl hl
          · intro v hv hvs
            simp at hv
            rcases hv with hv | hvrl
            · have hle := a_rankS v hv hvs
              omega
            · rcases hvrl with hvr | hvl
              · subst v
                exact False.elim (hrS_contra hvs)
              · subst v
                rfl
          · intro v hv hvt
            simp at hv
            rcases hv with hv | hvrl
            · have hle := a_rankT v hv hvt
              omega
            · rcases hvrl with hvr | hvl
              · subst v
                rw [heq_r_l]
              · subst v
                exact False.elim (hr_notT_l hvt)
          · intro e he
            have happend := Matchings.altEdges_append_pair (pathToLeft tree (tree.treeParent r) (tree.htree_parent_mem r hrT)) a_odd a_ne (a := r) (b := l)
            rw [happend.1] at he
            simp at he
            rcases he with he | he
            · exact a_fwd e he
            · subst e
              have hlast : (pathToLeft tree (tree.treeParent r) (tree.htree_parent_mem r hrT)).getLast a_ne = tree.treeParent r := a_last a_ne
              refine ⟨hrT, ?_, ?_⟩
              · rw [hlast]
              · rw [hlast]
                exact tree.htree_not_matching r hrT
          · intro e he
            have happend := Matchings.altEdges_append_pair (pathToLeft tree (tree.treeParent r) (tree.htree_parent_mem r hrT)) a_odd a_ne (a := r) (b := l)
            rw [happend.2] at he
            simp at he
            rcases he with he | he
            · exact a_bwd e he
            · subst e
              simpa [r] using leftPartner_mem M (tree.hleft_matched l hl hlu)
  exact hmain (tree.rank l) l hl rfl

/-- The **augmenting path** of the Hungarian algorithm: extend the alternating
path from the root `u` to `l` with the tight edge `(l, r)`, where `r` is a free
right vertex.  (CLRS §25.3.) -/
noncomputable def augmentingPath {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) {l : V} (hl : l ∈ tree.S) {r : V} : List V :=
  pathToLeft tree l hl ++ [r]

/-- A tight edge lies in the graph: feasibility of the potential forces the
edge to be present, because the graph is complete on `L × R`. -/
lemma tight_edge_mem_E (P : Problem V) {y : V → ℝ} {l r : V} (ht : P.Tight y l r) :
    (l, r) ∈ P.G.E := by
  rcases ht with ⟨hlL, hrR, _⟩
  exact P.h_complete l hlL r hrR

/-- The augmenting path is a genuine alternating path: it is vertex-simple,
alternates tight tree edges (and the final tight edge) with matching edges,
starts at the free root `u`, and ends at the free right vertex `r`. -/
lemma augmentingPath_isAugmenting {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) {l r : V} (hl : l ∈ tree.S) (hrR : r ∈ P.G.R)
    (hrNotT : r ∉ tree.T) (hfree : M.IsUnmatchedRight r) (ht : P.Tight y l r) :
    Matchings.IsAugmentingPath P.G M (augmentingPath tree hl (r := r)) := by
  let p := augmentingPath tree hl (r := r)
  let q := pathToLeft tree l hl
  have hp_ne : q ≠ [] := (pathToLeft_props P tree l hl).1
  have hp_odd : Odd q.length := (pathToLeft_props P tree l hl).2.2.2.1
  have hr_notin_q : r ∉ q := by
    intro hmem
    rcases (pathToLeft_props P tree l hl).2.2.2.2.2.1 r hmem with hS | hT
    · exact P.not_mem_S_of_mem_R tree.hS_subset hrR hS
    · have hmat : M.IsMatchedRight r := (M.mem_matchedRight_iff r).mp (tree.hT_matched r hT)
      rcases hmat with ⟨l', hlr⟩
      exact hfree l' hlr
  have hlast : q.getLast hp_ne = l := (pathToLeft_props P tree l hl).2.2.1 hp_ne
  have hhead : q.head hp_ne = tree.u := (pathToLeft_props P tree l hl).2.1 hp_ne
  change Matchings.IsAugmentingPath P.G M (q ++ [r])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨(pathToLeft_props P tree l hl).2.2.2.2.1, by simp, ?_⟩
    · intro v hv b hb
      simp at hb
      subst b
      intro hvr
      exact hr_notin_q (by simpa [q, hvr] using hv)
  · rw [List.length_append]
    simp
    rcases hp_odd with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [hk]
    ring
  · rw [List.length_append]
    simp
    rcases hp_odd with ⟨k, hk⟩
    omega
  · intro h
    rw [List.head_append_of_ne_nil (w₁ := h) hp_ne, hhead]
    exact tree.hS_subset tree.hu_mem
  · intro h r' hmem
    rw [List.head_append_of_ne_nil (w₁ := h) hp_ne, hhead] at hmem
    exact tree.hu_free r' hmem
  · intro h
    rw [List.getLast_append_of_right_ne_nil q [r] (by simp)]
    exact hrR
  · intro h l' hmem
    rw [List.getLast_append_of_right_ne_nil q [r] (by simp)] at hmem
    exact hfree l' hmem
  · intro e he
    have happend := Matchings.altEdges_append_single q hp_odd hp_ne (r := r)
    rw [happend.1] at he
    simp at he
    rcases he with he | he
    · rcases (pathToLeft_props P tree l hl).2.2.2.2.2.2.2.2.1 e he with ⟨hT2, hpar, hnotM⟩
      have he1S : e.1 ∈ tree.S := by simpa [hpar] using (tree.htree_parent_mem e.2 hT2)
      exact ⟨P.h_complete e.1 (tree.hS_subset he1S) e.2 (tree.hT_subset hT2), hnotM⟩
    · subst e
      have hlast' : (q.getLast hp_ne, r) = (l, r) := by
        rw [hlast]
      rw [hlast']
      have heE : (l, r) ∈ P.G.E := P.h_complete l (tree.hS_subset hl) r hrR
      have hnotM : (l, r) ∉ M.edges := tight_edge_not_matching tree hl hrR hrNotT ht
      exact ⟨heE, hnotM⟩
  · intro e he
    have happend := Matchings.altEdges_append_single q hp_odd hp_ne (r := r)
    rw [happend.2] at he
    exact (pathToLeft_props P tree l hl).2.2.2.2.2.2.2.2.2 e he

/-- **Augmentation step** (CLRS §25.3): a tight edge from the tree `S` to a
free right vertex outside `T` yields an augmenting path, so the matching can be
enlarged by one edge. -/
theorem exists_augment_of_tight_free {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) {l r : V} (hl : l ∈ tree.S) (hrR : r ∈ P.G.R)
    (hrNotT : r ∉ tree.T) (hfree : M.IsUnmatchedRight r) (ht : P.Tight y l r) :
    ∃ M' : Matching V P.G, M'.size = M.size + 1 := by
  exact Matchings.exists_augment (augmentingPath_isAugmenting tree hl hrR hrNotT hfree ht)

/-- **Tree-growth step** (CLRS §25.3): a tight edge from `S` to a right vertex
`r` outside `T` that is matched to `w` grows the alternating tree by adding
`r` to `T` and `w` to `S`.  The rank of the two new vertices is one more than
the rank of `l`. -/
noncomputable def growTree {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (l rn : V) (hl : l ∈ tree.S) (hrR : rn ∈ P.G.R)
    (hrNotT : rn ∉ tree.T) (ht : P.Tight y l rn) (hrMatched : rn ∈ M.matchedRight) :
    HungarianTree P y M :=
  let w : V := matchedPartner M hrMatched
  have hwS : w ∉ tree.S := by
    intro hw
    have hrT : rn ∈ tree.T :=
      tree.hpartner_in_T w hw (by
        intro h
        have hlr : (tree.u, rn) ∈ M.edges := h ▸ matchedPartner_mem M hrMatched
        exact tree.hu_free rn hlr) rn (matchedPartner_mem M hrMatched)
    exact hrNotT hrT
  let parent' : V → V := fun v => if v = rn then l else tree.treeParent v
  let rank' : V → ℕ := fun v => if v = w ∨ v = rn then tree.rank l + 1 else tree.rank v
  { u := tree.u
    S := insert w tree.S
    T := insert rn tree.T
    hS_subset := by
      intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact M.left_mem_L (matchedPartner_mem M hrMatched)
      · exact tree.hS_subset hv
    hT_subset := by
      intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact hrR
      · exact tree.hT_subset hv
    hu_mem := by
      simp [Finset.mem_insert, tree.hu_mem]
    hu_free := tree.hu_free
    hT_matched := by
      intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact hrMatched
      · exact tree.hT_matched v hv
    hpartner_in_S := by
      intro r' hr' l'' hlr'
      rw [Finset.mem_insert] at hr'
      rcases hr' with hmem | hr'
      · subst r'
        have hl'' : l'' = w := M.h_unique_right l'' w rn hlr' (matchedPartner_mem M hrMatched)
        constructor
        · simp [Finset.mem_insert, hl'']
        · intro hlu
          have hl'u : w = tree.u := hl'' ▸ hlu
          have hlr : (tree.u, rn) ∈ M.edges := hl'u ▸ matchedPartner_mem M hrMatched
          exact tree.hu_free rn hlr
      · rcases tree.hpartner_in_S r' hr' l'' hlr' with ⟨hS, hne⟩
        exact ⟨by simp [Finset.mem_insert, hS], hne⟩
    hleft_matched := by
      intro l' hl' hne
      rw [Finset.mem_insert] at hl'
      rcases hl' with rfl | hl'
      · exact (M.mem_matchedLeft_iff w).mpr ⟨rn, matchedPartner_mem M hrMatched⟩
      · exact tree.hleft_matched l' hl' hne
    hpartner_in_T := by
      intro l' hl' hne r' hlr'
      rw [Finset.mem_insert] at hl'
      rcases hl' with rfl | hl'
      · have hrr' : r' = rn := (M.h_unique_left w rn r' (matchedPartner_mem M hrMatched) hlr').symm
        simp [Finset.mem_insert, hrr']
      · simp [Finset.mem_insert, tree.hpartner_in_T l' hl' hne r' hlr']
    treeParent := parent'
    htree_parent_mem := by
      intro r' hr'
      rw [Finset.mem_insert] at hr'
      rcases hr' with hmem | hr'
      · subst r'
        simp [parent', hl]
      · have hrr' : r' ≠ rn := by
          intro h
          exact hrNotT (h ▸ hr')
        have hpar : parent' r' = tree.treeParent r' := by simp [parent', hrr']
        rw [hpar]
        simp [Finset.mem_insert, tree.htree_parent_mem r' hr']
    htree_tight := by
      intro r' hr'
      rw [Finset.mem_insert] at hr'
      rcases hr' with hmem | hr'
      · subst r'
        simpa [parent'] using ht
      · have hrr' : r' ≠ rn := by
          intro h
          exact hrNotT (h ▸ hr')
        have hpar : parent' r' = tree.treeParent r' := by simp [parent', hrr']
        rw [hpar]
        exact tree.htree_tight r' hr'
    htree_not_matching := by
      intro r' hr'
      rw [Finset.mem_insert] at hr'
      rcases hr' with hmem | hr'
      · subst r'
        simpa [parent'] using tight_edge_not_matching tree hl hrR hrNotT ht
      · have hrr' : r' ≠ rn := by
          intro h
          exact hrNotT (h ▸ hr')
        have hpar : parent' r' = tree.treeParent r' := by simp [parent', hrr']
        rw [hpar]
        exact tree.htree_not_matching r' hr'
    rank := rank'
    hrank_u := by
      have huw : tree.u ≠ w := by
        intro h
        have hlr : (tree.u, rn) ∈ M.edges := h ▸ matchedPartner_mem M hrMatched
        exact tree.hu_free rn hlr
      have hur : tree.u ≠ rn := by
        intro h
        exact P.G.not_mem_R_of_mem_L (h ▸ tree.hS_subset tree.hu_mem) hrR
      simp [rank', huw, hur, tree.hrank_u]
    hrank_lt := by
      intro r' hr'
      rw [Finset.mem_insert] at hr'
      rcases hr' with hmem | hr'
      · subst r'
        have hwl : l ≠ w := by
          intro h
          exact hwS (h ▸ hl)
        have hrl : l ≠ rn := by
          intro h
          exact P.G.not_mem_R_of_mem_L (tree.hS_subset hl) (h ▸ hrR)
        simp [rank', parent', hwl, hrl]
      · have hrp : tree.treeParent r' ≠ w := by
          intro h
          exact hwS (h ▸ tree.htree_parent_mem r' hr')
        have hrr' : r' ≠ rn := by
          intro h
          exact hrNotT (h ▸ hr')
        have hr'w : r' ≠ w := by
          intro h
          have hwL : r' ∈ P.G.L := by
            rw [h]
            exact M.left_mem_L (matchedPartner_mem M hrMatched)
          exact P.G.not_mem_L_of_mem_R (tree.hT_subset hr') hwL
        have hrpr : tree.treeParent r' ≠ rn := by
          intro h
          exact P.G.not_mem_R_of_mem_L
            (tree.hS_subset (tree.htree_parent_mem r' hr')) (h ▸ hrR)
        have hpar : parent' r' = tree.treeParent r' := by simp [parent', hrr']
        rw [hpar]
        simp [rank', hrp, hrr', hr'w, hrpr]
        exact tree.hrank_lt r' hr'
    hrank_match := by
      intro r' hr' l'' hlr'
      rw [Finset.mem_insert] at hr'
      rcases hr' with hmem | hr'
      · subst r'
        have hl'' : l'' = w := M.h_unique_right l'' w rn hlr' (matchedPartner_mem M hrMatched)
        simp [rank', hl'']
      · have hrr' : r' ≠ rn := by
          intro h
          exact hrNotT (h ▸ hr')
        have hl''w : l'' ≠ w := by
          intro h
          have hlr : (w, rn) ∈ M.edges := matchedPartner_mem M hrMatched
          have hrr'' : r' = rn := (M.h_unique_left w rn r' hlr (by rwa [← h])).symm
          exact hrr' hrr''
        have hl''rn : l'' ≠ rn := by
          intro h
          exact P.G.not_mem_R_of_mem_L (M.left_mem_L hlr') (h ▸ hrR)
        have hr'w : r' ≠ w := by
          intro h
          have hwL : r' ∈ P.G.L := by
            rw [h]
            exact M.left_mem_L (matchedPartner_mem M hrMatched)
          exact P.G.not_mem_L_of_mem_R (tree.hT_subset hr') hwL
        simp [rank', hrr', hl''w, hl''rn, hr'w]
        exact tree.hrank_match r' hr' l'' hlr'
  }

/-- The trivial alternating tree rooted at a free left vertex `u`: `S = {u}`,
`T = ∅`. -/
noncomputable def initialTree {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (u : V) (huL : u ∈ P.G.L) (hu_free : M.IsUnmatchedLeft u) :
    HungarianTree P y M :=
  { u := u
    S := {u}
    T := ∅
    hS_subset := by
      intro v hv
      rw [Finset.mem_singleton] at hv
      subst v
      exact huL
    hT_subset := by
      intro v hv
      simp at hv
    hu_mem := by simp
    hu_free := hu_free
    hT_matched := by
      intro r hr
      simp at hr
    hpartner_in_S := by
      intro r hr
      simp at hr
    hleft_matched := by
      intro l hl hne
      rw [Finset.mem_singleton] at hl
      subst l
      exact (hne rfl).elim
    hpartner_in_T := by
      intro l hl hne r hlr
      rw [Finset.mem_singleton] at hl
      subst l
      exact (hne rfl).elim
    treeParent := fun _ => u
    htree_parent_mem := by
      intro r hr
      simp at hr
    htree_tight := by
      intro r hr
      simp at hr
    htree_not_matching := by
      intro r hr
      simp at hr
    rank := fun v => if v = u then 0 else 1
    hrank_u := by simp
    hrank_lt := by
      intro r hr
      simp at hr
    hrank_match := by
      intro r hr
      simp at hr
  }

/-- Rebuilding a tree under the adjusted potential: raising `S` and lowering
`T` by `δ` keeps the tree edges tight, so the same sets, parents and ranks form
a valid tree for the new potential. -/
noncomputable def adjustTree {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (δ : ℝ) :
    HungarianTree P (P.adjustPotential y δ tree.S tree.T) M :=
  { u := tree.u
    S := tree.S
    T := tree.T
    hS_subset := tree.hS_subset
    hT_subset := tree.hT_subset
    hu_mem := tree.hu_mem
    hu_free := tree.hu_free
    hT_matched := tree.hT_matched
    hpartner_in_S := tree.hpartner_in_S
    hleft_matched := tree.hleft_matched
    hpartner_in_T := tree.hpartner_in_T
    treeParent := tree.treeParent
    htree_parent_mem := tree.htree_parent_mem
    htree_tight := by
      intro r hr
      exact P.adjust_preserves_tight_of_Tree tree.hS_subset tree.hT_subset
        (tree.htree_parent_mem r hr) hr (tree.htree_tight r hr)
    htree_not_matching := tree.htree_not_matching
    rank := tree.rank
    hrank_u := tree.hrank_u
    hrank_lt := tree.hrank_lt
    hrank_match := tree.hrank_match
  }

/-- **Local progress** (CLRS §25.3): from any alternating tree, either the
matching can be augmented by one edge, or the potential can be adjusted so that
the tree strictly grows.  This is the engine of termination: each step either
enlarges the matching or enlarges `T`, and both are bounded, so the Hungarian
loop cannot run forever. -/
theorem augmentable_or_adjustable {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (hy : P.Feasible y) :
    (∃ M' : Matching V P.G, M'.size = M.size + 1) ∨
    ∃ y' : V → ℝ, P.Feasible y' ∧ ∃ tree' : HungarianTree P y' M,
      tree.T.card < tree'.T.card := by
  by_cases htight : ∃ l ∈ tree.S, ∃ r, r ∈ P.G.R ∧ r ∉ tree.T ∧ P.Tight y l r
  · rcases htight with ⟨l, hl, r, hrR, hrNotT, ht⟩
    by_cases hfree : M.IsUnmatchedRight r
    · exact Or.inl (exists_augment_of_tight_free tree hl hrR hrNotT hfree ht)
    · have hrMatched : r ∈ M.matchedRight := by
        have hnot : ¬ M.IsUnmatchedRight r := hfree
        rw [M.isUnmatchedRight_iff_not_matched] at hnot
        exact (M.mem_matchedRight_iff r).mpr (of_not_not hnot)
      let tree' := growTree tree l r hl hrR hrNotT ht hrMatched
      refine Or.inr ⟨y, hy, ⟨tree', ?_⟩⟩
      have hTnot : r ∉ tree.T := hrNotT
      rw [show tree'.T = insert r tree.T by rfl]
      rw [Finset.card_insert_of_notMem hTnot]
      exact Nat.lt_succ_self (tree.T.card)
  · have hps := potential_step P tree hy
    let y' : V → ℝ := P.adjustPotential y (P.slackMin y tree.S tree.T
      (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree)) tree.S tree.T
    have hy' : P.Feasible y' := by
      simpa [y'] using hps.1
    let tree' : HungarianTree P y' M := adjustTree tree (P.slackMin y tree.S tree.T
      (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree))
    have htight' : ∃ l ∈ tree.S, ∃ r, r ∈ P.G.R ∧ r ∉ tree.T ∧ P.Tight y' l r := by
      simpa [y'] using hps.2
    rcases htight' with ⟨l, hl, r, hrR, hrNotT, ht'⟩
    by_cases hfree : M.IsUnmatchedRight r
    · exact Or.inl (exists_augment_of_tight_free tree' hl hrR hrNotT hfree ht')
    · have hrMatched : r ∈ M.matchedRight := by
        have hnot : ¬ M.IsUnmatchedRight r := hfree
        rw [M.isUnmatchedRight_iff_not_matched] at hnot
        exact (M.mem_matchedRight_iff r).mpr (of_not_not hnot)
      let tree'' := growTree tree' l r hl hrR hrNotT ht' hrMatched
      refine Or.inr ⟨y', hy', ⟨tree'', ?_⟩⟩
      have hTnot : r ∉ tree'.T := hrNotT
      rw [show tree''.T = insert r tree'.T by rfl]
      rw [Finset.card_insert_of_notMem hTnot]
      exact Nat.lt_succ_self (tree'.T.card)

/-- Edges of the matching are in lockstep with the tree: an edge has its left
endpoint in `S` iff its right endpoint is in `T`.  This keeps the matching in
the equality graph across potential adjustments. -/
lemma tree_lockstep {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) : ∀ e ∈ M.edges, (e.1 ∈ tree.S ↔ e.2 ∈ tree.T) := by
  intro e he
  constructor
  · intro heS
    by_cases heu : e.1 = tree.u
    · exact False.elim (tree.hu_free e.2 (heu ▸ he))
    · exact tree.hpartner_in_T e.1 heS heu e.2 he
  · intro heT
    exact (tree.hpartner_in_S e.2 heT e.1 he).1

/-- Single-edge augmentation that preserves tightness: inserting a tight
non-matching edge whose endpoints are both unmatched enlarges the matching by
one, and the enlarged matching still lies in the equality graph. -/
lemma exists_augment_single_tight (P : Problem V) {y : V → ℝ} {M : Matching V P.G}
    (htight : P.IsTightMatching y M) {l r : V}
    (hE : (l, r) ∈ P.G.E) (hM : (l, r) ∉ M.edges)
    (hl : M.IsUnmatchedLeft l) (hr : M.IsUnmatchedRight r)
    (ht : P.Tight y l r) :
    ∃ M' : Matching V P.G, M'.size = M.size + 1 ∧ P.IsTightMatching y M' := by
  refine ⟨{ edges := insert (l, r) M.edges
            h_subset := Finset.insert_subset hE M.h_subset
            h_unique_left := ?_
            h_unique_right := ?_ }, ?hsize, ?htight'⟩
  · intro l₂ r₁ r₂ h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨e1a, e1b⟩ | h₁ <;> rcases h₂ with ⟨e2a, e2b⟩ | h₂
    · exact e1b.trans e2b.symm
    · exact (hl r₂ (e1a ▸ h₂)).elim
    · exact (hl r₁ (e2a ▸ h₁)).elim
    · exact M.h_unique_left l₂ r₁ r₂ h₁ h₂
  · intro l₁ l₂ r₃ h₁ h₂
    simp only [Finset.mem_insert, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨e1a, e1b⟩ | h₁ <;> rcases h₂ with ⟨e2a, e2b⟩ | h₂
    · exact e1a.trans e2a.symm
    · exact (hr l₂ (e1b ▸ h₂)).elim
    · exact (hr l₁ (e2b ▸ h₁)).elim
    · exact M.h_unique_right l₁ l₂ r₃ h₁ h₂
  · show (insert (l, r) M.edges).card = M.size + 1
    rw [Finset.card_insert_of_notMem hM]
    rfl
  · intro e he
    simp at he
    rcases he with he | he
    · subst e
      simpa using ht.2.2
    · exact htight e he

/-- Swap step that preserves tightness: replacing a matching edge `(l', r)` by
a tight non-matching edge `(l, r)` keeps the matching in the equality graph. -/
lemma exists_swap_tight (P : Problem V) {y : V → ℝ} {M : Matching V P.G}
    (htight : P.IsTightMatching y M) {l r l' : V}
    (hE : (l, r) ∈ P.G.E) (hM : (l, r) ∉ M.edges) (hM' : (l', r) ∈ M.edges)
    (hl : M.IsUnmatchedLeft l) (hne : l ≠ l') (ht : P.Tight y l r) :
    ∃ M₁ : Matching V P.G, M₁.size = M.size ∧ M₁.IsUnmatchedLeft l' ∧
      (∀ e, e ∈ M₁.edges ↔ e = (l, r) ∨ (e ∈ M.edges ∧ e ≠ (l', r))) ∧
      P.IsTightMatching y M₁ := by
  refine ⟨{ edges := insert (l, r) (M.edges.erase (l', r))
            h_subset := Finset.insert_subset hE
              ((Finset.erase_subset _ _).trans M.h_subset)
            h_unique_left := ?_
            h_unique_right := ?_ }, ?hsize, ?hun, ?hmem, ?htight'⟩
  · intro l₂ r₁ r₂ h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨e1a, e1b⟩ | ⟨-, h₁⟩ <;> rcases h₂ with ⟨e2a, e2b⟩ | ⟨-, h₂⟩
    · exact e1b.trans e2b.symm
    · exact (hl r₂ (e1a ▸ h₂)).elim
    · exact (hl r₁ (e2a ▸ h₁)).elim
    · exact M.h_unique_left l₂ r₁ r₂ h₁ h₂
  · intro l₁ l₂ r₃ h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨e1a, e1b⟩ | ⟨hne₁, h₁⟩ <;> rcases h₂ with ⟨e2a, e2b⟩ | ⟨hne₂, h₂⟩
    · exact e1a.trans e2a.symm
    · exact (hne₂ (Prod.ext (M.h_unique_right l₂ l' r (e1b ▸ h₂) hM') e1b)).elim
    · exact (hne₁ (Prod.ext (M.h_unique_right l₁ l' r (e2b ▸ h₁) hM') e2b)).elim
    · exact M.h_unique_right l₁ l₂ r₃ h₁ h₂
  · show (insert (l, r) (M.edges.erase (l', r))).card = M.size
    have hnotin : (l, r) ∉ M.edges.erase (l', r) := fun h =>
      hM (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnotin, Finset.card_erase_of_mem hM',
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨(l', r), hM'⟩)]
    rfl
  · intro r₂ h
    simp only [Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq] at h
    rcases h with ⟨e1, -⟩ | ⟨hne2, hmem⟩
    · exact hne e1.symm
    · exact hne2 (Prod.ext rfl (M.h_unique_left l' r r₂ hM' hmem).symm)
  · intro e
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h2, h1⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h2, h1⟩
  · intro e he
    simp at he
    rcases he with he | he
    · subst e
      simpa using ht.2.2
    · exact htight e he.2

/-- **Augmentation preserves tightness** (CLRS §25.3): if `M` lies in the
equality graph of a potential `y` and every forward edge of an augmenting path
is tight, then the enlarged matching `M'` also lies in the equality graph.
This is the invariant that keeps the algorithm's matching inside the equality
graph across augmentations. -/
theorem exists_augment_tight {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (htight : P.IsTightMatching y M) {p : List V}
    (hp : Matchings.IsAugmentingPath P.G M p)
    (htightF : ∀ e ∈ (Matchings.altEdges p).1, P.Tight y e.1 e.2) :
    ∃ M' : Matching V P.G, M'.size = M.size + 1 ∧ P.IsTightMatching y M' := by
  classical
  suffices aux : ∀ (n : ℕ) (M : Matching V P.G) (p : List V), p.length ≤ n →
      P.IsTightMatching y M → Matchings.IsAugmentingPath P.G M p →
      (∀ e ∈ (Matchings.altEdges p).1, P.Tight y e.1 e.2) →
      ∃ M' : Matching V P.G, M'.size = M.size + 1 ∧ P.IsTightMatching y M' from
    aux p.length M p le_rfl htight hp htightF
  intro n
  induction n with
  | zero =>
      intro M p hlen htight hp htightF
      have h2 := hp.length_ge
      omega
  | succ n ih =>
      intro M p hlen htight hp htightF
      cases p with
      | nil =>
        have h2 := hp.length_ge
        simp at h2
      | cons l t =>
        cases t with
        | nil =>
          have h2 := hp.length_ge
          simp at h2
        | cons r rest =>
          cases rest with
          | nil =>
            have hfw := hp.forward (l, r) List.mem_cons_self
            exact exists_augment_single_tight P htight hfw.1 hfw.2
              (hp.head_unmatched (by simp)) (hp.getLast_unmatched (by simp))
              (htightF (l, r) List.mem_cons_self)
          | cons l' rest' =>
            have hne_p : l :: r :: l' :: rest' ≠ [] := by simp
            have hnd := hp.nodup
            rw [List.nodup_cons] at hnd
            obtain ⟨hl_notin, hnd⟩ := hnd
            rw [List.nodup_cons] at hnd
            obtain ⟨hr_notin, hnd⟩ := hnd
            have hfw := hp.forward (l, r) List.mem_cons_self
            have hbw := hp.backward (l', r) List.mem_cons_self
            have hhu : ∀ r₂, (l, r₂) ∉ M.edges := hp.head_unmatched hne_p
            have hll : l ≠ l' := fun h =>
              hl_notin (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨M₁, hM₁size, hM₁un, hM₁mem, htight₁⟩ :=
              exists_swap_tight P htight hfw.1 hfw.2 hbw hhu hll
                (htightF (l, r) List.mem_cons_self)
            have hgl : (l :: r :: l' :: rest').getLast hne_p =
                (l' :: rest').getLast (by simp) := by
              simp [List.getLast_cons]
            have htail : Matchings.IsAugmentingPath P.G M₁ (l' :: rest') := by
              refine ⟨hnd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have h2 := hp.length_even
                have h4 := hp.length_ge
                simp only [List.length_cons] at h2 h4 ⊢
                obtain ⟨k, hk⟩ := h2
                exact ⟨k - 1, by omega⟩
              · have h2 := hp.length_even
                have h4 := hp.length_ge
                simp only [List.length_cons] at h2 h4 ⊢
                obtain ⟨k, hk⟩ := h2
                omega
              · intro _
                exact (P.G.hE_subset _ (M.h_subset hbw)).1
              · intro _ r₂ h
                exact hM₁un r₂ h
              · intro _
                have := hp.getLast_mem_R hne_p
                rwa [hgl] at this
              · intro _ l₂ h
                rw [hM₁mem] at h
                rcases h with h | ⟨hmem, -⟩
                · obtain ⟨-, e2⟩ := Prod.mk.inj h
                  have hrmem : r ∈ l' :: rest' := by
                    have hglmem := List.getLast_mem (l := l' :: rest') (by simp)
                    rwa [e2] at hglmem
                  exact absurd hrmem hr_notin
                · exact hp.getLast_unmatched hne_p l₂ (hgl ▸ hmem)
              · intro e he
                have hf := hp.forward e (List.mem_cons_of_mem _ he)
                refine ⟨hf.1, fun hmem => ?_⟩
                rw [hM₁mem] at hmem
                rcases hmem with h | ⟨hmem, -⟩
                · obtain ⟨e1, -⟩ := Prod.mk.inj h
                  have hm2 := Matchings.fst_mem_of_mem_altEdges_left he
                  rw [e1] at hm2
                  exact hl_notin (List.mem_cons_of_mem _ hm2)
                · exact hf.2 hmem
              · intro e he
                have hb := hp.backward e (List.mem_cons_of_mem _ he)
                have hne : e ≠ (l', r) := by
                  intro hcontra
                  have hm2 := Matchings.snd_mem_of_mem_altEdges_right he
                  rw [hcontra] at hm2
                  exact hr_notin hm2
                exact (hM₁mem e).mpr (Or.inr ⟨hb, hne⟩)
            have htightF' : ∀ e ∈ (Matchings.altEdges (l' :: rest')).1, P.Tight y e.1 e.2 := by
              intro e he
              have hmem' : e ∈ (Matchings.altEdges (l :: r :: l' :: rest')).1 := by
                change e ∈ (l, r) :: (Matchings.altEdges (l' :: rest')).1
                exact List.mem_cons_of_mem _ he
              exact htightF e hmem'
            obtain ⟨M₂, hM₂, htight₂⟩ := ih M₁ (l' :: rest') (by
              have := hp.length_ge
              simp only [List.length_cons] at hlen this ⊢
              omega) htight₁ htail htightF'
            exact ⟨M₂, by omega, htight₂⟩

/-- The augmenting path of a Hungarian tree augments the matching and the
enlarged matching stays in the equality graph: the path's forward edges are
tight tree edges plus the final tight edge, and its backward edges are
matching edges. -/
theorem exists_augment_of_tight_free_tight {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (htight : P.IsTightMatching y M) {l r : V}
    (hl : l ∈ tree.S) (hrR : r ∈ P.G.R) (hrNotT : r ∉ tree.T)
    (hfree : M.IsUnmatchedRight r) (ht : P.Tight y l r) :
    ∃ M' : Matching V P.G, M'.size = M.size + 1 ∧ P.IsTightMatching y M' := by
  let q := pathToLeft tree l hl
  have hp_ne : q ≠ [] := (pathToLeft_props P tree l hl).1
  have hp_odd : Odd q.length := (pathToLeft_props P tree l hl).2.2.2.1
  have htightF : ∀ e ∈ (Matchings.altEdges (augmentingPath tree hl (r := r))).1,
      P.Tight y e.1 e.2 := by
    intro e he
    change e ∈ (Matchings.altEdges (q ++ [r])).1 at he
    have happend := Matchings.altEdges_append_single q hp_odd hp_ne (r := r)
    rw [happend.1] at he
    simp at he
    rcases he with he | he
    · rcases (pathToLeft_props P tree l hl).2.2.2.2.2.2.2.2.1 e he with ⟨hT2, hpar, hnotM⟩
      rw [← hpar]
      exact tree.htree_tight e.2 hT2
    · have hlast : q.getLast hp_ne = l := (pathToLeft_props P tree l hl).2.2.1 hp_ne
      rw [hlast] at he
      simpa [he] using ht
  exact exists_augment_tight htight (augmentingPath_isAugmenting tree hl hrR hrNotT hfree ht)
    htightF

/-- **Local progress with tightness**: from any alternating tree, either the
matching augments by one edge (staying in the equality graph of whatever
potential is current at the augmentation), or the potential can be adjusted so
that the matching stays tight and the tree strictly grows.  This is the form
of progress the terminating loop iterates. -/
theorem augmentable_or_adjustable_tight {P : Problem V} {y : V → ℝ} {M : Matching V P.G}
    (tree : HungarianTree P y M) (hy : P.Feasible y) (htight : P.IsTightMatching y M) :
    (∃ (M' : Matching V P.G) (y' : V → ℝ),
      P.Feasible y' ∧ P.IsTightMatching y' M' ∧ M'.size = M.size + 1) ∨
    ∃ y' : V → ℝ, P.Feasible y' ∧ P.IsTightMatching y' M ∧
      ∃ tree' : HungarianTree P y' M, tree.T.card < tree'.T.card := by
  by_cases htight_edge : ∃ l ∈ tree.S, ∃ r, r ∈ P.G.R ∧ r ∉ tree.T ∧ P.Tight y l r
  · rcases htight_edge with ⟨l, hl, r, hrR, hrNotT, ht⟩
    by_cases hfree : M.IsUnmatchedRight r
    · rcases exists_augment_of_tight_free_tight tree htight hl hrR hrNotT hfree ht with ⟨M', hsize, ht'⟩
      exact Or.inl ⟨M', y, hy, ht', hsize⟩
    · have hrMatched : r ∈ M.matchedRight := by
        have hnot : ¬ M.IsUnmatchedRight r := hfree
        rw [M.isUnmatchedRight_iff_not_matched] at hnot
        exact (M.mem_matchedRight_iff r).mpr (of_not_not hnot)
      let tree' := growTree tree l r hl hrR hrNotT ht hrMatched
      refine Or.inr ⟨y, hy, htight, ⟨tree', ?_⟩⟩
      have hTnot : r ∉ tree.T := hrNotT
      rw [show tree'.T = insert r tree.T by rfl]
      rw [Finset.card_insert_of_notMem hTnot]
      exact Nat.lt_succ_self (tree.T.card)
  · have hps := potential_step P tree hy
    let y' : V → ℝ := P.adjustPotential y (P.slackMin y tree.S tree.T
      (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree)) tree.S tree.T
    have hy' : P.Feasible y' := by
      simpa [y'] using hps.1
    have htight' : P.IsTightMatching y' M := by
      unfold y'
      exact P.adjust_preserves_tight_of_matching htight tree.hS_subset tree.hT_subset
        (tree_lockstep tree)
    let tree' : HungarianTree P y' M := adjustTree tree (P.slackMin y tree.S tree.T
      (tree_S_nonempty tree) (tree_R_diff_T_nonempty tree))
    have htight_edge' : ∃ l ∈ tree.S, ∃ r, r ∈ P.G.R ∧ r ∉ tree.T ∧ P.Tight y' l r := by
      simpa [y'] using hps.2
    rcases htight_edge' with ⟨l, hl, r, hrR, hrNotT, ht'⟩
    by_cases hfree : M.IsUnmatchedRight r
    · rcases exists_augment_of_tight_free_tight tree' htight' hl hrR hrNotT hfree ht' with ⟨M', hsize, ht''⟩
      exact Or.inl ⟨M', y', hy', ht'', hsize⟩
    · have hrMatched : r ∈ M.matchedRight := by
        have hnot : ¬ M.IsUnmatchedRight r := hfree
        rw [M.isUnmatchedRight_iff_not_matched] at hnot
        exact (M.mem_matchedRight_iff r).mpr (of_not_not hnot)
      let tree'' := growTree tree' l r hl hrR hrNotT ht' hrMatched
      refine Or.inr ⟨y', hy', htight', ⟨tree'', ?_⟩⟩
      have hTnot : r ∉ tree'.T := hrNotT
      rw [show tree''.T = insert r tree'.T by rfl]
      rw [Finset.card_insert_of_notMem hTnot]
      exact Nat.lt_succ_self (tree'.T.card)

/-- **Inner loop** (CLRS §25.3, termination of the tree phase): iterating
`augmentable_or_adjustable_tight` from any alternating tree, the tree grows
strictly (`T` is bounded by `R`), so finitely many potential-adjustment steps
force an augmentation.  From any tree the matching can be enlarged by one edge,
with the enlarged matching still in the equality graph of a feasible potential. -/
theorem innerLoop (P : Problem V) (M : Matching V P.G) (y : V → ℝ)
    (tree : HungarianTree P y M) (hy : P.Feasible y) (htight : P.IsTightMatching y M) :
    ∃ (M' : Matching V P.G) (y' : V → ℝ),
      P.Feasible y' ∧ P.IsTightMatching y' M' ∧ M'.size = M.size + 1 := by
  classical
  have hmain : ∀ n : ℕ, ∀ (y : V → ℝ) (tree : HungarianTree P y M),
      P.G.R.card - tree.T.card ≤ n → P.Feasible y → P.IsTightMatching y M →
      ∃ (M' : Matching V P.G) (y' : V → ℝ),
        P.Feasible y' ∧ P.IsTightMatching y' M' ∧ M'.size = M.size + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro y tree hle hy ht
        rcases augmentable_or_adjustable_tight tree hy ht with hcase | hcase
        · rcases hcase with ⟨M', y', hy', ht', hsize⟩
          exact ⟨M', y', hy', ht', hsize⟩
        · rcases hcase with ⟨y', hy', htM', tree', hT⟩
          have hless_n : P.G.R.card - tree'.T.card < n := by
            have hTsub : tree'.T.card ≤ P.G.R.card := Finset.card_le_card tree'.hT_subset
            omega
          exact ih (P.G.R.card - tree'.T.card) hless_n y' tree' le_rfl hy' htM'
  exact hmain (P.G.R.card - tree.T.card) y tree le_rfl hy htight

/-- A non-perfect matching leaves some left vertex unmatched. -/
lemma free_left_vertex_of_not_perfect (P : Problem V) (M : Matching V P.G)
    (hperf : ¬ M.Perfect) : ∃ u : V, u ∈ P.G.L ∧ M.IsUnmatchedLeft u := by
  classical
  have hML : M.matchedLeft ⊆ P.G.L := by
    intro v hv
    rw [M.mem_matchedLeft_iff v] at hv
    exact M.mem_L_of_isMatchedLeft hv
  have hcard : M.matchedLeft.card ≤ P.G.L.card := Finset.card_le_card hML
  have hne : M.matchedLeft.card ≠ P.G.L.card := by
    intro h
    apply hperf
    rw [M.matchedLeft_card] at h
    exact h
  have hlt : M.matchedLeft.card < P.G.L.card := lt_of_le_of_ne hcard hne
  have hne' : (P.G.L \ M.matchedLeft).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hML]
    omega
  rcases hne' with ⟨u, hmem⟩
  refine ⟨u, (Finset.mem_sdiff.mp hmem).1, ?_⟩
  rw [M.isUnmatchedLeft_iff_not_matched]
  rw [← M.mem_matchedLeft_iff u]
  exact (Finset.mem_sdiff.mp hmem).2

/-- **Outer loop** (CLRS §25.3, termination): repeating the inner loop, the
matching grows by one edge each time and is bounded by a perfect matching, so
the Hungarian algorithm reaches a perfect matching that still lies in the
equality graph of a feasible potential. -/
theorem exists_perfect_tight (P : Problem V) (M : Matching V P.G) (y : V → ℝ)
    (hy : P.Feasible y) (htight : P.IsTightMatching y M) :
    ∃ (M' : Matching V P.G) (y' : V → ℝ),
      P.Feasible y' ∧ P.IsTightMatching y' M' ∧ M'.Perfect := by
  classical
  have hmain : ∀ n : ℕ, ∀ (M : Matching V P.G) (y : V → ℝ),
      P.G.L.card - M.size ≤ n → P.Feasible y → P.IsTightMatching y M →
      ∃ (M' : Matching V P.G) (y' : V → ℝ),
        P.Feasible y' ∧ P.IsTightMatching y' M' ∧ M'.Perfect := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro M y hle hy ht
        by_cases hperf : M.Perfect
        · exact ⟨M, y, hy, ht, hperf⟩
        · rcases free_left_vertex_of_not_perfect P M hperf with ⟨u, huL, hu_free⟩
          let tree := initialTree (P := P) (y := y) (M := M) u huL hu_free
          rcases innerLoop P M y tree hy ht with ⟨M₁, y₁, hy₁, ht₁, hsize₁⟩
          have hMs : M.size < P.G.L.card := by
            have hne : M.size ≠ P.G.L.card := hperf
            have hle : M.size ≤ P.G.L.card := by
              calc
                M.size = M.matchedLeft.card := M.matchedLeft_card.symm
                _ ≤ P.G.L.card := Finset.card_le_card (by
                  intro v hv
                  rw [M.mem_matchedLeft_iff v] at hv
                  exact M.mem_L_of_isMatchedLeft hv)
            exact lt_of_le_of_ne hle hne
          have hless_n : P.G.L.card - M₁.size < n := by
            have hMs' : M.size + 1 ≤ P.G.L.card := Nat.succ_le_of_lt hMs
            rw [hsize₁]
            omega
          exact ih (P.G.L.card - M₁.size) hless_n M₁ y₁ le_rfl hy₁ ht₁
  exact hmain (P.G.L.card - M.size) M y le_rfl hy htight

/-- **Termination and optimality** (CLRS §25.3): the Hungarian loop, started
from any feasible potential and a matching in its equality graph, terminates
with a perfect matching in the equality graph, which by Lemma 25.8 is an
optimal assignment. -/
theorem exists_optimal_via_algorithm (P : Problem V) (M : Matching V P.G) (y : V → ℝ)
    (hy : P.Feasible y) (htight : P.IsTightMatching y M) :
    ∃ M' : Matching V P.G, P.Optimal M' := by
  rcases exists_perfect_tight P M y hy htight with ⟨M', y', hy', ht', hperf'⟩
  exact ⟨M', perfect_tight_optimal P hy' M' hperf' ht'⟩

/-- The initial label of a left vertex in the starting potential: the minimum
weight over the edges incident to `l`.  (CLRS §25.3, initialization.) -/
noncomputable def initialLabel (P : Problem V) (l : V) (hl : l ∈ P.G.L) : ℝ :=
  (P.G.R.image (fun r => P.w l r)).min' (by
    have hLpos : 0 < P.G.L.card := Finset.card_pos.mpr ⟨l, hl⟩
    rw [P.h_eq_card] at hLpos
    exact Finset.image_nonempty.mpr (Finset.card_pos.mp hLpos))

/-- A left vertex's initial label is at most every incident edge weight. -/
lemma initialLabel_le (P : Problem V) (l : V) (hl : l ∈ P.G.L) (r : V) (hr : r ∈ P.G.R) :
    P.initialLabel l hl ≤ P.w l r := by
  unfold initialLabel
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)

/-- The starting potential of the Hungarian algorithm: each left vertex `l`
carries the minimum incident edge weight, and right vertices carry `0`.  This
potential is feasible. -/
noncomputable def initialPotential (P : Problem V) : V → ℝ :=
  fun l => if hl : l ∈ P.G.L then P.initialLabel l hl else 0

/-- The initial potential is feasible. -/
lemma initialPotential_feasible (P : Problem V) : P.Feasible P.initialPotential := by
  intro l hl r hr
  have hr_notL : r ∉ P.G.L := P.G.not_mem_L_of_mem_R hr
  have hle : P.initialLabel l hl ≤ P.w l r := P.initialLabel_le l hl r hr
  simpa [initialPotential, hl, hr_notL] using hle

/-- **The Hungarian algorithm solves the assignment problem** (CLRS §25.3):
started from the empty matching and the initial feasible potential, the loop
terminates with an optimal assignment. -/
theorem hungarian_constructs_optimal (P : Problem V) : ∃ M : Matching V P.G, P.Optimal M := by
  classical
  have hfeas : P.Feasible P.initialPotential := P.initialPotential_feasible
  have ht : P.IsTightMatching P.initialPotential (Matching.empty P.G) := by
    simp [Matching.empty, IsTightMatching]
  exact exists_optimal_via_algorithm P (Matching.empty P.G) P.initialPotential hfeas ht

end Problem

end AssignmentProblem

end CLRS
