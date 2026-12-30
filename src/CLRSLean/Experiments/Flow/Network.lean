import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.S1_ShortestAugmentingPath

/-!
# Integral flows and independently checkable cuts

The executable data are natural capacities and skew-symmetric integer entries.
The proofs embed both in the real-valued network of Chapter 24. A checker
uses only the proposed flow and cut. It does not run a path search.
-/

namespace CLRS.Experiments.EK

open CLRS.Chapter26 Finset

variable {V : Type} [Fintype V] [DecidableEq V]

structure Network (V : Type) where
  cap : V → V → ℕ
  s : V
  t : V
  distinct : s ≠ t
  diagonal : ∀ u, cap u u = 0

abbrev Matrix (V : Type) := V → V → ℤ

variable (g : Network V)

noncomputable def Network.model : FlowNetwork V :=
  ⟨fun u v => g.cap u v, g.s, g.t, by intros; positivity, by simp [g.diagonal], g.distinct⟩

def Feasible (f : Matrix V) : Prop :=
  (∀ u v, f u v ≤ (g.cap u v : ℤ)) ∧
  (∀ u v, f u v = -f v u) ∧
  (∀ u, u ≠ g.s → u ≠ g.t → ∑ v, f u v = 0)

instance (f : Matrix V) : Decidable (Feasible g f) := by
  unfold Feasible
  infer_instance

def Closed (f : Matrix V) (S : Finset V) : Prop :=
  g.s ∈ S ∧ g.t ∉ S ∧ ∀ u ∈ S, ∀ v ∉ S, f u v = (g.cap u v : ℤ)

instance (f : Matrix V) (S : Finset V) : Decidable (Closed g f S) := by
  unfold Closed
  infer_instance

structure State where
  f : Matrix V
  valid : Feasible g f

variable {g}

noncomputable def State.flow (a : State g) : Flow V g.model where
  f u v := a.f u v
  hcapacity := by
    intro u v
    change (a.f u v : ℝ) ≤ (g.cap u v : ℝ)
    exact_mod_cast a.valid.1 u v
  hskew_symm := by
    intro u v
    exact_mod_cast a.valid.2.1 u v
  hconservation := by
    intro u hu hv
    exact_mod_cast a.valid.2.2 u hu hv

def value (g : Network V) (f : Matrix V) : ℤ := ∑ v, f g.s v

def capacity (g : Network V) (S : Finset V) : ℕ := ∑ u ∈ S, ∑ v ∈ Sᶜ, g.cap u v

def budget (g : Network V) : ℕ := ∑ v, g.cap g.s v

theorem State.value_eq (a : State g) : a.flow.value = (value g a.f : ℝ) := by
  simp [State.flow, Flow.value, Network.model, value]

omit [DecidableEq V] in
theorem State.value_le (a : State g) : value g a.f ≤ (budget g : ℤ) := by
  simp only [value, budget, Nat.cast_sum]
  exact sum_le_sum fun v _ => a.valid.1 g.s v

theorem State.cut (a : State g) {S : Finset V} (hc : Closed g a.f S) :
    a.flow.value = (capacity g S : ℝ) ∧ a.flow.isMaximal := by
  have eq : a.flow.value = (capacity g S : ℝ) := by
    rw [← a.flow.netFlow_eq_value S hc.1 hc.2.1]
    simp only [Flow.netFlowAcrossCut, capacity, Nat.cast_sum, State.flow]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    exact_mod_cast hc.2.2 u hu v (mem_compl.mp hv)
  refine ⟨eq,fun b => ?_⟩
  rw [eq]
  simpa [capacity, Network.model] using a.flow.value_le_cut_capacity b S hc.1 hc.2.1

/-- Verify arbitrary raw entries. The certificate must include both endpoints
of the cut condition and every conservation and capacity constraint. -/
def check (g : Network V) (f : Matrix V) (S : Finset V) : Bool :=
  decide (Feasible g f ∧ Closed g f S)

theorem check_sound {f : Matrix V} {S : Finset V} (h : check g f S) :
    Feasible g f ∧ value g f = (capacity g S : ℤ) ∧
    ∀ b : Flow V g.model, b.value ≤ (value g f : ℝ) := by
  obtain ⟨ok,cut⟩ := of_decide_eq_true h
  let a : State g := ⟨f,ok⟩
  obtain ⟨eq,mx⟩ := a.cut cut
  rw [a.value_eq] at eq
  refine ⟨ok,by exact_mod_cast eq,fun b => ?_⟩
  rw [show (value g f : ℝ) = a.flow.value from a.value_eq.symm]
  exact mx b

def available (a : State g) (u v : V) := (g.cap u v : ℤ) - a.f u v

theorem available_eq (a : State g) (u v : V) :
    (available a u v : ℝ) = a.flow.residualCapacity u v := by
  simp [available, State.flow, Flow.residualCapacity, Network.model]

theorem edge_iff (a : State g) (u v : V) :
    a.flow.residualEdge u v ↔ 0 < available a u v := by
  rw [Flow.residualEdge, ← available_eq]
  norm_cast

def empty (g : Network V) : State g :=
  ⟨fun _ _ => 0, by simp [Feasible]⟩

end CLRS.Experiments.EK
