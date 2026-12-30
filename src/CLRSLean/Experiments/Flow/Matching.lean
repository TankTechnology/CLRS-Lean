import CLRSLean.Experiments.Flow.EdmondsKarp
import CLRSLean.FourthEdition.Chapter_25.Section_25_1_Maximum_Bipartite_Matching.S1_Matching_API

/-!
# Integer matching with a vertex-cover witness

The unit-capacity construction produces an actual integer flow. To turn
its final cut into a cover, choose one original endpoint of every crossing
arc. This also works when an internal unit arc crosses the cut.
-/

namespace CLRS.Experiments.Bipartite

open CLRS.Chapter26 Finset

@[reducible] def sumOrder {X Y : Type} [LinearOrder X] [LinearOrder Y] : LinearOrder (X ⊕ Y) :=
  { LinearOrder.lift' (toLex : X ⊕ Y → X ⊕ₗ Y) toLex.injective with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := by
      intro x y
      rw [(LinearOrder.lift' (toLex : X ⊕ Y → X ⊕ₗ Y) toLex.injective).compare_eq_compareOfLessAndEq x y]
      congr 1 }

attribute [local instance] sumOrder

abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n

/-- Unambiguous left and right vertex numbering, including empty partitions. -/
def graph (m n : ℕ) (adj : Fin m → Fin n → Bool) : BipartiteGraph (Vertex m n) where
  L := univ.disjSum ∅
  R := (∅ : Finset (Fin m)).disjSum univ
  h_disjoint := by ext x; cases x <;> simp
  h_cover := by ext x; cases x <;> simp
  E := univ.filter fun e => (match e with
    | (.inl l, .inr r) => adj l r
    | _ => false) = true
  hE_subset := by
    rintro ⟨(_|_),(_|_)⟩ <;> simp

variable {V : Type} [Fintype V] [LinearOrder V] (G : BipartiteGraph V)

def Valid (E : Finset (V × V)) :=
  E ⊆ G.E ∧
  (∀ l i j, (l,i) ∈ E → (l,j) ∈ E → i = j) ∧
  (∀ i j r, (i,r) ∈ E → (j,r) ∈ E → i = j)

instance (E : Finset (V × V)) : Decidable (Valid G E) := by unfold Valid; infer_instance

def Cover (C : Finset V) := ∀ e ∈ G.E, e.1 ∈ C ∨ e.2 ∈ C

instance (C : Finset V) : Decidable (Cover G C) := by unfold Cover; infer_instance

def check (E : Finset (V × V)) (C : Finset V) :=
  decide (Valid G E ∧ Cover G C ∧ E.card = C.card)

theorem weak (M : Matching V G) {C : Finset V} (h : Cover G C) : M.size ≤ C.card := by
  let pick (e : V × V) := if e.1 ∈ C then e.1 else e.2
  apply card_le_card_of_injOn pick
  · intro e he
    have := h e (M.h_subset he)
    simp only [pick,mem_coe]
    split <;> tauto
  · rintro ⟨l,r⟩ h₁ ⟨l',r'⟩ h₂ eq
    simp only [pick] at eq
    split_ifs at eq with h₃ h₄ h₅
    · subst l'
      exact Prod.ext rfl (M.h_unique_left l r r' h₁ h₂)
    · exact (G.not_mem_R_of_mem_L (M.left_mem_L h₁) (eq.symm ▸ M.right_mem_R h₂)).elim
    · exact (G.not_mem_R_of_mem_L (M.left_mem_L h₂) (eq ▸ M.right_mem_R h₁)).elim
    · subst r'
      exact Prod.ext (M.h_unique_right l l' r h₁ h₂) rfl

theorem check_sound {E : Finset (V × V)} {C : Finset V} (h : check G E C = true) :
    (∃ M : Matching V G, M.edges = E ∧ M.IsMaximum) ∧ Cover G C ∧
    (∀ D, Cover G D → C.card ≤ D.card) := by
  obtain ⟨ok,hc,hsize⟩ := of_decide_eq_true h
  let M : Matching V G := ⟨E,ok.1,ok.2.1,ok.2.2⟩
  exact ⟨⟨M,rfl,fun N => (weak G N hc).trans hsize.ge⟩,hc,
    fun _ hD => hsize.ge.trans (weak G M hD)⟩

def unitCap : V ⊕ Bool → V ⊕ Bool → ℕ
  | .inr true, .inl l => if l ∈ G.L then 1 else 0
  | .inl l, .inl r => if (l,r) ∈ G.E then 1 else 0
  | .inl r, .inr false => if r ∈ G.R then 1 else 0
  | _, _ => 0

def network : EK.Network (V ⊕ Bool) where
  cap := unitCap G
  s := .inr true
  t := .inr false
  distinct := by simp
  diagonal := by
    rintro (v|(_|_))
    · have : (v,v) ∉ G.E := fun hv =>
        G.not_mem_R_of_mem_L (G.hE_subset _ hv).1 (G.hE_subset _ hv).2
      simp [unitCap,this]
    · rfl
    · rfl

theorem cap_eq (u v : V ⊕ Bool) :
    (network G).model.c u v = (toFlowNetwork V G).c u v := by
  rcases u with (u|(_|_)) <;> rcases v with (v|(_|_)) <;>
    simp [EK.Network.model,network,unitCap,toFlowNetwork,capFunc,apply_ite]

/-- Exact transport to the network in the textbook reduction. -/
noncomputable def chapter (a : EK.State (network G)) : Flow (V ⊕ Bool) (toFlowNetwork V G) where
  f := a.flow.f
  hcapacity := by intro u v; rw [← cap_eq]; exact a.flow.hcapacity _ _
  hskew_symm := a.flow.hskew_symm
  hconservation := a.flow.hconservation

theorem integral (a : EK.State (network G)) : (chapter G a).IsIntegral :=
  fun u v => ⟨a.f u v,rfl⟩

def decode (a : EK.State (network G)) : Finset (V × V) :=
  univ.filter fun e => a.f (.inl e.1) (.inl e.2) = 1

theorem decoded (a : EK.State (network G)) :
    decode G a = (matchingOfIntegralFlow (chapter G a) (integral G a)).edges := by
  ext e
  simp [decode,matchingOfIntegralFlow,chapter,EK.State.flow]

theorem decoded_size (a : EK.State (network G)) :
    ((decode G a).card : ℤ) = EK.value (network G) a.f := by
  rw [decoded]
  have h := matchingOfIntegralFlow_size (chapter G a) (integral G a)
  change (↑(matchingOfIntegralFlow _ _).edges.card : ℝ) = a.flow.value at h
  rw [a.value_eq] at h
  exact_mod_cast h

def crossing (S : Finset (V ⊕ Bool)) :=
  (S ×ˢ Sᶜ).filter fun e => unitCap G e.1 e.2 = 1

theorem crossing_card (S : Finset (V ⊕ Bool)) :
    (crossing G S).card = EK.capacity (network G) S := by
  rw [crossing,card_filter,sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rcases u with (u|(_|_)) <;> rcases v with (v|(_|_)) <;>
    simp [network,unitCap]

def endVertex (e : (V ⊕ Bool) × (V ⊕ Bool)) :=
  if e.1 = .inr true then e.2 else e.1

def cover (S : Finset (V ⊕ Bool)) : Finset V :=
  univ.filter fun v => Sum.inl v ∈ (crossing G S).image endVertex

theorem cover_le (S : Finset (V ⊕ Bool)) : (cover G S).card ≤ (crossing G S).card := by
  refine le_trans (b := ((crossing G S).image endVertex).card) ?_ card_image_le
  exact card_le_card_of_injOn Sum.inl (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => Sum.inl.inj h)

theorem covers (S : Finset (V ⊕ Bool)) (hs : Sum.inr true ∈ S) (ht : Sum.inr false ∉ S) :
    Cover G (cover G S) := by
  rintro ⟨l,r⟩ h
  obtain ⟨hl,hr⟩ := G.hE_subset _ h
  by_cases h₁ : Sum.inl l ∈ S
  · by_cases h₂ : Sum.inl r ∈ S
    · right
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr
        ⟨(.inl r,.inr false), by simp [crossing,h₂,ht,unitCap,hr],by simp [endVertex]⟩⟩
    · left
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr
        ⟨(.inl l,.inl r),by simp [crossing,h₁,h₂,unitCap,h],by simp [endVertex]⟩⟩
  · left
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr
      ⟨(.inr true,.inl l),by simp [crossing,hs,h₁,unitCap,hl],by simp [endVertex]⟩⟩

structure Result (V : Type) where
  edges : Finset (V × V)
  vertices : Finset V
  probes : ℕ

def matching : Result V :=
  let z := EK.edmondsKarp (network G)
  ⟨decode G z.state,cover G z.cut,z.probes⟩

theorem matching_checked : check G (matching G).edges (matching G).vertices = true := by
  let z := EK.edmondsKarp (network G)
  let M := matchingOfIntegralFlow (chapter G z.state) (integral G z.state)
  have h := covers G z.cut z.closed.1 z.closed.2.1
  have h₁ : (decode G z.state).card = (crossing G z.cut).card := by
    rw [crossing_card]
    exact_mod_cast (decoded_size G z.state).trans (EK.edmondsKarp_correct (network G)).2.1
  have h₂ : (decode G z.state).card ≤ (cover G z.cut).card := by
    rw [decoded]
    exact weak G M h
  apply decide_eq_true
  refine ⟨?_,h,le_antisymm h₂ ((cover_le G z.cut).trans h₁.ge)⟩
  change Valid G (decode G z.state)
  rw [decoded]
  exact ⟨M.h_subset,M.h_unique_left,M.h_unique_right⟩

theorem matching_correct :
    (∃ M : Matching V G, M.edges = (matching G).edges ∧ M.IsMaximum) ∧
    Cover G (matching G).vertices ∧ (matching G).edges.card = (matching G).vertices.card :=
  ⟨(check_sound G (matching_checked G)).1,(of_decide_eq_true (matching_checked G)).2⟩

theorem matching_work :
    (matching G).probes ≤ (G.L.card + 1) * ((Fintype.card V + 2) * (Fintype.card V + 2)^2) := by
  have h : EK.budget (network G) = G.L.card := by
    simp [EK.budget,network,unitCap,Fintype.sum_sum_type]
  simpa only [matching,h,Fintype.card_sum,Fintype.card_bool] using (EK.edmondsKarp_work (network G)).1

/-- Small, deliberately exponential reference implementation using no flows. -/
def directSize := (G.E.powerset.filter (Valid G)).sup card

theorem direct_agrees :
    directSize G = (matching G).edges.card ∧
    (directSize G : ℤ) = EK.value (network G) (EK.edmondsKarp (network G)).state.f := by
  obtain ⟨M,hm,hmax⟩ := (matching_correct G).1
  have h : directSize G = (matching G).edges.card := by
    rw [← hm]
    apply le_antisymm
    · apply Finset.sup_le
      intro E hE
      obtain ⟨hsub,h₁,h₂⟩ := (mem_filter.mp hE).2
      exact hmax ⟨E,hsub,h₁,h₂⟩
    · exact le_sup (f := card) (b := M.edges)
        (mem_filter.mpr ⟨mem_powerset.mpr M.h_subset,M.h_subset,M.h_unique_left,M.h_unique_right⟩)
  exact ⟨h,by rw [h]; exact decoded_size G _⟩

end CLRS.Experiments.Bipartite
