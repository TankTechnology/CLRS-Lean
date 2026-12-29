import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.SparseExecution.EarlyStop

/-!
# 24.2. Edmonds–Karp with paired, indexed residual records

Capacity rows are scanned once to discover positive arcs. Their symmetric
support is enumerated without duplicates, so antiparallel arcs have distinct
directed capacities and use the same two records for cancellation.
The reverse index is stored once per record. An augmentation reads that link
and writes two residual capacities for every traversed edge.

The counters report row probes, record initialization and residual writes.
They exclude dictionary construction and lookup internals, real arithmetic,
persistent-vector copying, and the separately studied BFS and bottleneck work.
-/

noncomputable section
namespace CLRS.Chapter26.SparseEK.Indexed
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : FlowNetwork V}

/-- Read all columns in a single capacity row. -/
def row (G : FlowNetwork V) (u : V) : List (V × V) :=
  ((univ : Finset V).toList.filter fun v => 0 < G.c u v).map (Prod.mk u)

/-- Build a valid sparse input directly from the capacity rows. -/
def fromRows (G : FlowNetwork V) : CapacityInput G where
  arcs := univ.toList.flatMap (row G)
  nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro u _
      exact List.Nodup.map (by intro x y h; exact (Prod.mk.inj h).2)
        ((nodup_toList _).filter _)
    refine (List.nodup_iff_pairwise_ne.mp (nodup_toList _)).imp ?_
    intro x y h
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hx hy
    simp [row] at hx hy
    exact h (hx.2.trans hy.2.symm)
  mem_iff := by simp [row]

/-- One probe per column in each row, including zeros. -/
def probes (G : FlowNetwork V) : ℕ :=
  ∑ u : V, ((univ : Finset V).toList.map fun v => G.c u v).length

theorem probes_eq (G : FlowNetwork V) : probes G = (Fintype.card V)^2 := by
  simp [probes, pow_two]

/-- Deduplicate only after including the reverse of each positive arc. -/
def keys (input : CapacityInput G) : List (V × V) :=
  (input.arcs ++ input.arcs.map Prod.swap).toFinset.toList

variable (input : CapacityInput G)

theorem mem_keys (u v : V) : (u,v) ∈ keys input ↔ (u,v) ∈ support G := by
  simp [keys, input.mem_iff]

abbrev Slot := Fin (keys input).length
abbrev Arc := {e : V × V // e ∈ keys input}

/-- Enumeration gives the address dictionary and its inverse. -/
def address : Arc input ≃ Slot input :=
  (List.Nodup.getEquiv (keys input) (nodup_toList _)).symm

def reverseArc (e : Arc input) : Arc input :=
  ⟨e.val.swap, by
    obtain ⟨⟨u,v⟩,h⟩ := e
    simpa [mem_keys, or_comm] using h⟩

structure Record (n : ℕ) where
  reverse : Fin n
  capacity : ℝ

abbrev Records := Vector (Record (keys input).length) (keys input).length
abbrev Table := Vector ℝ (keys input).length

/-- A slot has a permanent reverse link and its own original capacity. -/
def build : Records input := Vector.ofFn fun i =>
  let e := (address input).symm i
  ⟨address input (reverseArc input e), G.c e.val.1 e.val.2⟩

theorem build_spec (e : Arc input) :
    ((build input).get (address input e)).reverse = address input (reverseArc input e) ∧
    ((build input).get (address input e)).capacity = G.c e.val.1 e.val.2 := by
  simp [build]

theorem build_reverse (i : Slot input) :
    ((build input).get ((build input).get i).reverse).reverse = i := by
  obtain ⟨e,rfl⟩ := (address input).surjective i
  rw [(build_spec input e).1, (build_spec input _).1]
  rfl

theorem record_count : (keys input).length = (support G).card := by
  have he : (keys input).toFinset = support G := by
    ext ⟨u,v⟩
    simp [mem_keys]
  rw [← he, List.toFinset_card_of_nodup (show (keys input).Nodup from nodup_toList _)]

def initial : Table input :=
  let records := build input
  Vector.ofFn fun i => (records.get i).capacity

/-- Read implicit zeros off support. -/
def lookup (r : Table input) (e : V × V) : ℝ :=
  if he : e ∈ keys input then r.get (address input ⟨e, he⟩) else 0

theorem lookup_initial (u v : V) : lookup input (initial input) (u,v) = G.c u v := by
  unfold lookup
  split
  · simp [initial, build]
  · rename_i h
    simp [mem_keys] at h
    exact le_antisymm (G.hc_nonneg _ _) h.1

private def bumpAt (r : Table input) (i : Slot input) (d : ℝ) : Table input :=
  r.set i.val (r.get i + d) i.isLt

private theorem lookup_bump (r : Table input) (e : Arc input) (d : ℝ) (x : V × V) :
    lookup input (bumpAt input r (address input e) d) x =
      lookup input r x + if x = e.val then d else 0 := by
  unfold lookup
  split
  · rename_i h
    have he : (address input e).val = (address input ⟨x,h⟩).val ↔ x = e.val := by
      rw [← Fin.ext_iff, EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]
      exact eq_comm
    simp only [bumpAt, Vector.get_eq_getElem, Vector.getElem_set, he]
    split
    · subst x
      rfl
    · simp
  · rename_i h
    have ne : x ≠ e.val := by rintro rfl; exact h e.property
    simp [ne]

/-- The layout is constructed once and shared across all augmentations. -/
abbrev Layout := {records : Records input // records = build input}

def layout : Layout input := ⟨build input, rfl⟩

private theorem layout_eq (l : Layout input) : l = layout input := Subtype.ext l.property

/-- A path sends d units forward and makes d additional units available
in the reverse direction. -/
def pushUsing (l : Layout input) (r : Table input) (e : V × V) (d : ℝ) : Table input :=
  if he : e ∈ keys input then
    let i := address input ⟨e,he⟩
    let j := (l.val.get i).reverse
    bumpAt input (bumpAt input r i (-d)) j d
  else r

def push := pushUsing input (layout input)

theorem lookup_push (r : Table input) (u v : V) (he : (u,v) ∈ support G)
    (d : ℝ) (x y : V) :
    lookup input (push input r (u,v) d) (x,y) =
      lookup input r (x,y) - Flow.edgeDelta d u v x y := by
  rw [push, pushUsing, dif_pos ((mem_keys input _ _).mpr he)]
  dsimp only [layout]
  rw [(build_spec input _).1,
    lookup_bump, lookup_bump]
  simp only [reverseArc, Prod.swap_prod_mk, Prod.mk.injEq, Flow.edgeDelta]
  split_ifs <;> ring

/-- Traverse a list of support edges and count the actual residual writes. -/
def updateUsing (l : Layout input) (d : ℝ) : List (V × V) → Table input → Table input × ℕ
  | [], r => (r, 0)
  | e :: es, r =>
    let next := updateUsing l d es (pushUsing input l r e d)
    (next.1, next.2 + if e ∈ keys input then 2 else 0)

def update := updateUsing input (layout input)

theorem update_writes (d : ℝ) (es : List (V × V)) (r : Table input)
    (h : ∀ e ∈ es, e ∈ support G) :
    (update input d es r).2 = 2 * es.length := by
  unfold update
  induction es generalizing r with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    have he := (mem_keys input u v).mpr (h _ (by simp))
    simp [updateUsing, he, ih _ (fun a ha => h a (by simp [ha])), Nat.mul_add]

theorem update_read (d : ℝ) (vs : List V) (r : Table input)
    (h : ∀ e ∈ vs.consecutivePairs, e ∈ support G) (u v : V) :
    lookup input (update input d vs.consecutivePairs r).1 (u,v) =
      lookup input r (u,v) - Flow.pathDelta d vs u v := by
  unfold update
  induction vs generalizing r with
  | nil => simp [List.consecutivePairs, updateUsing, Flow.pathDelta]
  | cons a vs ih =>
    cases vs with
    | nil => simp [List.consecutivePairs, updateUsing, Flow.pathDelta]
    | cons b vs =>
      have he : (a :: b :: vs).consecutivePairs = (a,b) :: (b :: vs).consecutivePairs := rfl
      rw [he] at h ⊢
      simp only [updateUsing, ih _ (fun e hx => h e (by simp [hx])), Flow.pathDelta]
      rw [← push, lookup_push input _ a b (h (a,b) (by simp))]
      ring

/-- The decoded flow is read from the residual vector. -/
def decode (r : Table input) (x y : V) : ℝ := G.c x y - lookup input r (x,y)

structure State where
  records : Layout input
  table : Table input
  feasible : ∃ φ : Flow V G, decode input table = φ.f
  writes : ℕ

def State.flow (s : State input) : Flow V G where
  f := decode input s.table
  hcapacity := by obtain ⟨φ,h⟩ := s.feasible; rw [h]; exact φ.hcapacity
  hskew_symm := by obtain ⟨φ,h⟩ := s.feasible; rw [h]; exact φ.hskew_symm
  hconservation := by obtain ⟨φ,h⟩ := s.feasible; rw [h]; exact φ.hconservation

def start : State input :=
  let records := layout input
  { records := records
    table := Vector.ofFn fun i => (records.val.get i).capacity
    feasible := by
      refine ⟨zeroFlow G, ?_⟩
      change decode input (initial input) = _
      funext u v
      simp [decode, lookup_initial, zeroFlow]
    writes := 0 }

theorem State.residual (s : State input) (u v : V) :
    (s.flow input).residualCapacity u v = lookup input s.table (u,v) := by
  simp [Flow.residualCapacity, State.flow, decode]

private theorem supported (s : State input) (p : ShortestAugmentingPath (s.flow input)) :
    ∀ e ∈ p.path.edges, e ∈ support G := by
  rintro ⟨u,v⟩ h
  exact residual_mem_support (s.flow input) (p.path.residualEdge_of_mem_edges h)

private theorem decode_update (s : State input) (p : ShortestAugmentingPath (s.flow input)) :
    decode input (update input p.path.bottleneck p.path.edges s.table).1 =
      ((s.flow input).augment p.path).f := by
  funext u v
  unfold decode
  rw [Flow.ResidualPath.edges, update_read input _ p.path.vertices _ (supported input s p)]
  change _ = G.c u v - lookup input s.table (u,v) + Flow.pathDelta _ _ _ _
  ring

def augment (s : State input) (p : ShortestAugmentingPath (s.flow input)) : State input :=
  let result := updateUsing input s.records p.path.bottleneck p.path.edges s.table
  have hf : decode input result.1 = ((s.flow input).augment p.path).f := by
    unfold result
    rw [layout_eq input s.records]
    exact decode_update input s p
  ⟨s.records, result.1, ⟨_, hf⟩, s.writes + result.2⟩

theorem augment_flow (s : State input) (p : ShortestAugmentingPath (s.flow input)) :
    (augment input s p).flow input = (s.flow input).augment p.path := by
  have ext {φ ψ : Flow V G} (h : φ.f = ψ.f) : φ = ψ := by
    cases φ; cases ψ; cases h; rfl
  apply ext
  change decode input (updateUsing input s.records _ _ _).1 = _
  rw [layout_eq input s.records]
  exact decode_update input s p

theorem augment_writes (s : State input) (p : ShortestAugmentingPath (s.flow input)) :
    (augment input s p).writes = s.writes + 2 * p.path.edges.length := by
  simp only [augment, layout_eq input s.records]
  exact congrArg (s.writes + ·) (update_writes input _ _ _ (supported input s p))

/-- The only property needed from a search policy is that failure means
no augmenting path exists. Successful searches already carry shortestness. -/
structure Policy (G : FlowNetwork V) where
  find : (φ : Flow V G) → Option (ShortestAugmentingPath φ)
  failure : ∀ φ, find φ = none → ¬ φ.hasAugmentingPath

def sparsePolicy : Policy G :=
  let A := (prepare input.arcs).adjacency
  { find := fun φ => (search input A rfl φ).path
    failure := fun φ => (search_none_iff input A rfl φ).mp }

variable (policy : Policy G)

def step (s : State input) : State input :=
  match policy.find (s.flow input) with
  | none => s
  | some p => augment input s p

def run : ℕ → State input
  | 0 => start input
  | i+1 => step input policy (run i)

def timeline : Timeline G where
  flow i := (run input policy i).flow input
  path i := policy.find ((run input policy i).flow input)
  next i := by
    rw [run, step]
    cases policy.find ((run input policy i).flow input) with
    | none => rfl
    | some p => exact augment_flow _ _ _

/-- Count writes on the actual path choices of this run. -/
theorem run_writes (N : ℕ) :
    (run input policy N).writes ≤ N * (2 * (support G).card) := by
  induction N with
  | zero => simp [run, start]
  | succ n ih =>
    rw [run, step, Nat.succ_mul]
    split
    · omega
    · rename_i p h
      rw [augment_writes]
      exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (shortest_length_support _ p))

private theorem stable {i j : ℕ} (hij : i ≤ j)
    (h : policy.find ((run input policy i).flow input) = none) :
    run input policy j = run input policy i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [run, ih, step, h]

/-- The sparse timeline bound applies to any shortest-path policy. -/
theorem terminal (N : ℕ) (hn : (support G).card * Fintype.card V < N) :
    ¬ ((run input policy N).flow input).hasAugmentingPath := by
  intro h
  apply hn.not_ge
  apply (timeline input policy).all_steps_bound
  intro i hi
  cases he : policy.find ((run input policy i).flow input) with
  | none =>
    rw [stable input policy hi.le he] at h
    exact (policy.failure _ he h).elim
  | some p => exact ⟨p, he⟩

def executeIndexed :=
  run input policy ((keys input).length * Fintype.card V + 1)

def cut := (residualBFS ((executeIndexed input policy).flow input)).visited

theorem executeIndexed_terminal :
    ¬ ((executeIndexed input policy).flow input).hasAugmentingPath := by
  apply terminal
  rw [record_count]
  omega

/-- Equal value, without requiring the two executions to agree on any path. -/
theorem executeIndexed_value (reference : CapacityInput G) :
    ((executeIndexed input policy).flow input).value = (executeEarly reference).flow.value :=
  le_antisymm (executeEarly_maximal reference _)
    (Flow.maximal_of_noAugmentingPath _ (executeIndexed_terminal input policy) _)

/-- Check the indexed flow's own reachable side, independently of any
reference cut or BFS tie choices. -/
theorem executeIndexed_cut :
    let S := cut input policy
    G.s ∈ S ∧ G.t ∉ S ∧
      ((executeIndexed input policy).flow input).value = ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v := by
  let φ := (executeIndexed input policy).flow input
  let S := cut input policy
  have mem (v : V) : v ∈ S ↔ φ.augmentingPathReachable G.s v :=
    residualBFS_visited_iff_reachable _ _
  have hs := (mem G.s).mpr Relation.ReflTransGen.refl
  have ht := fun h => executeIndexed_terminal input policy ((mem G.t).mp h)
  refine ⟨hs, ht, (φ.netFlow_eq_value S hs ht).symm.trans ?_⟩
  unfold Flow.netFlowAcrossCut
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  refine le_antisymm (φ.hcapacity u v) (le_of_not_gt fun h => ?_)
  exact Finset.mem_compl.mp hv ((mem v).mpr (((mem u).mp hu).tail (sub_pos.mpr h)))

/-- Each support slot initializes one record. The extra work of updating
residuals is at most twice the support size per successful search. -/
theorem executeIndexed_writes :
    (executeIndexed input policy).writes ≤
      ((support G).card * Fintype.card V + 1) * (2 * (support G).card) := by
  unfold executeIndexed
  rw [record_count]
  exact run_writes _ _ _

end CLRS.Chapter26.SparseEK.Indexed
