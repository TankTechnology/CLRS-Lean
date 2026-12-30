import CLRSLean.Experiments.Flow.Search

/-!
# Edmonds–Karp on integral capacities

Each augmentation uses the full minimum residual capacity of a shortest
path. The sum of outgoing source capacities bounds the number of successful
steps. The final search supplies a saturated cut and counts its own probes.
This is a capacity-sensitive bound for the dense implementation.
-/

namespace CLRS.Experiments.EK

open CLRS.Chapter26 Finset

variable {V : Type} [Fintype V] [LinearOrder V] {g : Network V} {a : State g}

def Path.residuals (p : Path a) :=
  p.vertices.consecutivePairs.toFinset.image (fun e => available a e.1 e.2)

theorem Path.edges (p : Path a) : p.vertices.consecutivePairs = p.shortest.path.edges := by
  simp [Flow.ResidualPath.edges,p.correct]

theorem Path.nonempty (p : Path a) : p.residuals.Nonempty := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (Flow.AugmentingPath.edges_nonempty p.shortest.path)
  exact ⟨_,mem_image_of_mem _ (List.mem_toFinset.mpr (p.edges.symm ▸ hx))⟩

def Path.amount (p : Path a) : ℤ := p.residuals.min' p.nonempty

theorem Path.amount_eq (p : Path a) : (p.amount : ℝ) = p.shortest.path.bottleneck := by
  apply le_antisymm
  · unfold Flow.AugmentingPath.bottleneck
    rw [le_min'_iff]
    intro x hx
    obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp hx
    rw [← available_eq]
    have he' := List.mem_toFinset.mp he
    rw [← p.edges] at he'
    exact_mod_cast (min'_le p.residuals (available a u v)
      (mem_image_of_mem _ (List.mem_toFinset.mpr he')))
  · obtain ⟨⟨u,v⟩,he,eq⟩ := mem_image.mp (min'_mem _ p.nonempty)
    have he' := List.mem_toFinset.mp he
    rw [p.edges] at he'
    have hval : p.amount = available a u v := eq.symm
    rw [hval,available_eq]
    exact Flow.AugmentingPath.bottleneck_le_residualCapacity p.shortest.path he'

def Path.push (p : Path a) (u v : V) :=
  a.f u v + ((if (u,v) ∈ p.vertices.consecutivePairs then p.amount else 0) -
             (if (v,u) ∈ p.vertices.consecutivePairs then p.amount else 0))

theorem Path.push_eq (p : Path a) (u v : V) :
    (p.push u v : ℝ) = (a.flow.augment p.shortest.path).f u v := by
  change _ = (a.f u v : ℝ) + Flow.pathDelta _ _ _ _
  rw [Flow.pathDelta_eq_edgeIndicators_of_nodup _ _ _ _ p.shortest.path.nodup, p.correct]
  simp [push,apply_ite (Int.cast (R := ℝ)),p.amount_eq]

def Path.next (p : Path a) : State g where
  f := p.push
  valid := by
    let b := a.flow.augment p.shortest.path
    refine ⟨?_,?_,?_⟩
    · intro u v
      have h : (p.push u v : ℝ) ≤ (g.cap u v : ℝ) := by rw [p.push_eq]; exact b.hcapacity _ _
      exact_mod_cast h
    · intro u v
      have h : (p.push u v : ℝ) = -(p.push v u : ℝ) := by rw [p.push_eq,p.push_eq]; exact b.hskew_symm _ _
      exact_mod_cast h
    · intro u hu hv
      have h : ∑ v, (p.push u v : ℝ) = 0 := by
        simp_rw [p.push_eq]
        exact b.hconservation u hu hv
      exact_mod_cast h

theorem Path.increase (p : Path a) :
    value g p.next.f = value g a.f + p.amount ∧ 1 ≤ p.amount := by
  have eq : (value g p.next.f : ℝ) = a.flow.value + p.amount := by
    rw [p.amount_eq, ← Flow.augment_value]
    simp only [value,next,Int.cast_sum,Flow.value]
    exact sum_congr rfl (fun v _ => p.push_eq _ _)
  rw [a.value_eq] at eq
  have hp := Flow.AugmentingPath.bottleneck_pos p.shortest.path
  rw [← p.amount_eq] at hp
  have : (0 : ℤ) < p.amount := by exact_mod_cast hp
  exact ⟨by exact_mod_cast eq,by omega⟩

structure Event (V : Type) where
  route : List V
  amount : ℤ
  deriving Repr

structure Run (g : Network V) (fuel : ℕ) where
  state : State g
  cut : Finset V
  closed : Closed g state.f cut
  events : List (Event V)
  probes : ℕ
  bound : probes ≤ (fuel+1) * (Fintype.card V * Fintype.card V ^ 2)
  count : events.length ≤ fuel

def loop : (fuel : ℕ) → (a : State g) → (budget g : ℤ) ≤ value g a.f + fuel → Run g fuel
  | 0, a, h => by
    let b := search a
    match b.out with
    | .done cut hc => exact ⟨a,cut,hc,[],b.probes,by simpa using b.bound,le_rfl⟩
    | .found p =>
      obtain ⟨he,hp⟩ := p.increase
      have := p.next.value_le
      omega
  | k+1, a, h => by
    let b := search a
    match b.out with
    | .done cut hc => exact ⟨a,cut,hc,[],b.probes,b.bound.trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),Nat.zero_le _⟩
    | .found p =>
      let tail := loop k p.next (by obtain ⟨eq,hp⟩ := p.increase; omega)
      exact ⟨tail.state,tail.cut,tail.closed,⟨p.vertices,p.amount⟩ :: tail.events,
        tail.probes + b.probes,by rw [Nat.succ_mul]; exact Nat.add_le_add tail.bound b.bound,
        Nat.succ_le_succ tail.count⟩

/-- Integer Edmonds–Karp with a saturation certificate and successful augmentations. -/
def edmondsKarp (g : Network V) : Run g (budget g) :=
  loop _ (empty g) (by simp [value,empty])

theorem edmondsKarp_checked (g : Network V) :
    check g (edmondsKarp g).state.f (edmondsKarp g).cut = true :=
  decide_eq_true ⟨(edmondsKarp g).state.valid, (edmondsKarp g).closed⟩

theorem edmondsKarp_correct (g : Network V) :
    let r := edmondsKarp g
    r.state.flow.isMaximal ∧ (value g r.state.f : ℤ) = (capacity g r.cut : ℤ) ∧
      check g r.state.f r.cut = true := by
  have h := edmondsKarp_checked g
  exact ⟨((edmondsKarp g).state.cut (edmondsKarp g).closed).2,(check_sound h).2.1,h⟩

theorem edmondsKarp_work (g : Network V) :
    (edmondsKarp g).probes ≤ (budget g + 1) * (Fintype.card V * Fintype.card V ^ 2) ∧
    (edmondsKarp g).events.length ≤ budget g :=
  ⟨(edmondsKarp g).bound,(edmondsKarp g).count⟩

end CLRS.Experiments.EK
