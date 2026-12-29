import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.SparseExecution.Execution

/-!
# Terminating Edmonds–Karp with a minimum cut

Each successful search augments the flow and consumes one unit of fuel.
The first failed BFS returns its visited set immediately. The fixed-length
timeline bounds the required fuel and supplies a reference for the flow and
the charged work. It is used only in proofs.
-/

noncomputable section
namespace CLRS.Chapter26.SparseEK
open Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : FlowNetwork V}

structure EarlyResult (G : FlowNetwork V) extends ExecutionResult G where
  searches : ℕ
  cut : Finset V
  exhausted : Bool

namespace Early

variable (input : CapacityInput G) (A : SupportAdjacency V)
  (hA : A = (prepare input.arcs).adjacency)

/-- Invoke the continuation only after a successful augmentation. -/
def round (resume : ExecutionResult G → EarlyResult G) (prev : ExecutionResult G) :
    EarlyResult G :=
  let found := searchWithCut input A hA prev.flow
  match found.1.path with
  | none =>
    ⟨⟨prev.flow, prev.work + found.1.work, prev.augmentations⟩, 1, found.2, false⟩
  | some p =>
    let updated := augmentWithCost prev.flow p.path
    let next := resume ⟨updated.flow, prev.work + found.1.work + updated.work,
      prev.augmentations + 1⟩
    { next with searches := next.searches + 1 }

/-- The search count increases at each call, independently of the augmentation
counter. An empty fuel supply is observable and never treated as a failed BFS. -/
def run : ℕ → ExecutionResult G → EarlyResult G
  | 0, prev => ⟨prev, 0, ∅, true⟩
  | fuel + 1, prev =>
    round input A hA (run fuel) prev

theorem run_success (fuel : ℕ) (prev : ExecutionResult G)
    {p : ShortestAugmentingPath prev.flow} (hp : (search input A hA prev.flow).path = some p) :
    run input A hA (fuel + 1) prev =
      let r := run input A hA fuel (step input A hA prev)
      { r with searches := r.searches + 1 } := by
  unfold search at hp
  rw [run]
  simp only [round, step, search, hp]

theorem run_failure (fuel : ℕ) (prev : ExecutionResult G)
    (hp : (search input A hA prev.flow).path = none) :
    run input A hA (fuel + 1) prev =
      ⟨step input A hA prev, 1, (residualBFS prev.flow).visited, false⟩ := by
  unfold search at hp
  rw [run]
  simp only [round, step, search, hp, searchWithCut_visited]

theorem work_mono : Monotone (fun i => (iterate input A hA i).work) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [iterate_succ, step]
  split <;> dsimp only <;> omega

theorem augmentations_stable {i j : ℕ} (hij : i ≤ j)
    (h : ¬ (iterate input A hA i).flow.hasAugmentingPath) :
    (iterate input A hA j).augmentations = (iterate input A hA i).augmentations := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hn := (search_none_iff input A hA _).2 h
    rw [← iterate_stable input A hA hk h] at hn
    simp only [iterate_succ, step, hn, ih]

/-- Couple the current state to the original timeline at the same index.
Before the first failed search all preceding calls were augmentations. -/
theorem simulate (fuel i : ℕ)
    (hcount : (iterate input A hA i).augmentations = i)
    (henough : (support G).card * Fintype.card V < i + fuel) :
    let r := run input A hA fuel (iterate input A hA i)
    let old := iterate input A hA (i + fuel)
    r.exhausted = false ∧ r.searches + i = r.augmentations + 1 ∧
      r.flow = old.flow ∧ r.work ≤ old.work ∧
      r.augmentations = old.augmentations ∧ r.cut = (residualBFS r.flow).visited := by
  induction fuel generalizing i with
  | zero =>
    have ha := (timeline input A hA).augmentation_count_bound i
    rw [← iterate_augmentations] at ha
    omega
  | succ fuel ih =>
    dsimp only
    cases hp : (search input A hA (iterate input A hA i).flow).path with
    | none =>
      rw [run_failure input A hA fuel _ hp]
      have hn := (search_none_iff input A hA _).1 hp
      have he := iterate_stable input A hA (show i ≤ i + (fuel + 1) by omega) hn
      have hw := work_mono input A hA (show i+1 ≤ i+(fuel+1) by omega)
      refine ⟨rfl, ?_, ?_, hw, ?_, ?_⟩
      · simp [step, hp, hcount, Nat.add_comm]
      · simp [step, hp, he]
      · have hc := augmentations_stable input A hA (show i ≤ i + (fuel + 1) by omega) hn
        simp [step, hp, hc]
      · simp [step, hp]
    | some p =>
      have hnext : (iterate input A hA (i+1)).augmentations = i+1 := by
        simp [step, hp, hcount]
      have hs := ih (i+1) hnext (by omega)
      rw [show i+1+fuel = i+(fuel+1) by omega] at hs
      rw [run_success input A hA fuel _ hp]
      refine ⟨hs.1, ?_, hs.2.2⟩
      simpa only [iterate_succ, Nat.add_assoc, Nat.add_comm 1 i] using hs.2.1

end Early

/-- Start from zero flow. Preparation and vertex enumeration are charged once. -/
def executeEarly (input : CapacityInput G) : EarlyResult G :=
  let prepared := prepare input.arcs
  let vertices := countVertices (Finset.univ.toList : List V)
  let r := Early.run input prepared.adjacency rfl (prepared.work * vertices + 1)
    ⟨zeroFlow G, 0, 0⟩
  { r with work := prepared.work + vertices + r.work }

/-- The round cap never cuts short a search. The same deterministic paths yield
the same final flow as the reference, with no extra charged work. -/
theorem executeEarly_refines (input : CapacityInput G) :
    let r := executeEarly input
    r.exhausted = false ∧ r.searches = r.augmentations + 1 ∧
      r.flow = (execute input).flow ∧ r.work ≤ (execute input).work ∧
      r.augmentations = (execute input).augmentations ∧
      r.cut = (residualBFS r.flow).visited := by
  let fuel := (prepare input.arcs).work * countVertices (Finset.univ.toList : List V) + 1
  have enough : (support G).card * Fintype.card V < 0 + fuel := by
    simp only [fuel, prepare_work, input.length_eq, countVertices_eq, Finset.length_toList,
      Finset.card_univ, Nat.zero_add]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (support_card_le G))
  have h := Early.simulate input _ rfl fuel 0 rfl enough
  simp only [Nat.zero_add, Nat.add_zero, iterate_zero] at h
  exact ⟨h.1, h.2.1, h.2.2.1, Nat.add_le_add_left h.2.2.2.1 _, h.2.2.2.2⟩

theorem executeEarly_maximal (input : CapacityInput G) :
    (executeEarly input).flow.isMaximal := by
  rw [(executeEarly_refines input).2.2.1]
  exact execute_maximal input

theorem executeEarly_searches (input : CapacityInput G) :
    (executeEarly input).searches = (executeEarly input).augmentations + 1 :=
  (executeEarly_refines input).2.1

theorem executeEarly_augmentations_le (input : CapacityInput G) :
    (executeEarly input).augmentations ≤ 2 * (positiveArcs G).card * Fintype.card V := by
  rw [(executeEarly_refines input).2.2.2.2.1]
  exact execute_augmentations_le input

/-- The actual last visited set separates source and sink. Every outward arc
is saturated, giving equality with the returned flow value. -/
theorem executeEarly_cut (input : CapacityInput G) :
    let r := executeEarly input
    G.s ∈ r.cut ∧ G.t ∉ r.cut ∧ r.flow.value = ∑ u ∈ r.cut, ∑ v ∈ r.cutᶜ, G.c u v := by
  let r := executeEarly input
  have mem (v : V) : v ∈ r.cut ↔ r.flow.augmentingPathReachable G.s v := by
    rw [show r.cut = (residualBFS r.flow).visited from (executeEarly_refines input).2.2.2.2.2]
    exact residualBFS_visited_iff_reachable _ _
  have hs := (mem G.s).2 Relation.ReflTransGen.refl
  have ht : G.t ∉ r.cut := fun h => r.flow.not_maximal_of_hasAugmentingPath
    ((mem G.t).1 h) (executeEarly_maximal input)
  refine ⟨hs, ht, (r.flow.netFlow_eq_value r.cut hs ht).symm.trans ?_⟩
  unfold Flow.netFlowAcrossCut
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  refine le_antisymm (r.flow.hcapacity u v) (le_of_not_gt fun h => ?_)
  have edge : r.flow.residualEdge u v := sub_pos.mpr h
  exact Finset.mem_compl.mp hv ((mem v).mpr (((mem u).mp hu).tail edge))

/-- No other separating cut has smaller capacity. -/
theorem executeEarly_minimum (input : CapacityInput G) (S : Finset V)
    (hs : G.s ∈ S) (ht : G.t ∉ S) :
    let U := (executeEarly input).cut
    (∑ u ∈ U, ∑ v ∈ Uᶜ, G.c u v) ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v := by
  dsimp only
  rw [← (executeEarly_cut input).2.2]
  exact (executeEarly input).flow.value_le_cut_capacity _ S hs ht

theorem executeEarly_work_bound (input : CapacityInput G) (hE : 0 < (positiveArcs G).card) :
    (executeEarly input).work ≤ 130 * Fintype.card V * ((positiveArcs G).card)^2 :=
  (executeEarly_refines input).2.2.2.1.trans (execute_work_bound input hE)

theorem executeEarly_work_empty (input : CapacityInput G) (hE : (positiveArcs G).card = 0) :
    (executeEarly input).work ≤ Fintype.card V + 2 :=
  (executeEarly_refines input).2.2.2.1.trans (execute_work_empty input hE)

end CLRS.Chapter26.SparseEK
