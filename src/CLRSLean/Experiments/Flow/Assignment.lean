import CLRSLean.Experiments.Flow.Matching
import CLRSLean.FourthEdition.Chapter_25.Section_25_3_Hungarian_Algorithm.Execution

/-!
# Assignment certificates with exact signed weights

A matching and two sets of vertex labels can be checked independently of
any search procedure. The real-valued specification is the one used by
the chapter, including the lower bound for arbitrary perfect matchings.
-/

namespace CLRS.Experiments.Assignment

open Chapter26 AssignmentProblem AssignmentProblem.Problem Finset

attribute [local instance] Bipartite.sumOrder

variable {V : Type} [Fintype V] [LinearOrder V]

structure Input (V : Type) [Fintype V] [LinearOrder V] where
  G : BipartiteGraph V
  w : V → V → ℤ
  complete : ∀ l ∈ G.L, ∀ r ∈ G.R, (l, r) ∈ G.E
  balanced : G.L.card = G.R.card

def square (n : ℕ) (c : Fin n → Fin n → ℤ) : Input (Bipartite.Vertex n n) where
  G := Bipartite.graph n n fun _ _ => true
  w u v := match u,v with
    | .inl i,.inr j => c i j
    | _,_ => 0
  complete := by
    rintro (l|l) hl (r|r) hr <;> simp [Bipartite.graph] at *
  balanced := by simp [Bipartite.graph]

variable (P : Input V)

noncomputable def Input.model : Problem V :=
  ⟨P.G,fun l r => P.w l r,P.complete,P.balanced⟩

noncomputable def labels (y : V → ℤ) : V → ℝ := fun x => y x

def primal (E : Finset (V × V)) := ∑ e ∈ E, P.w e.1 e.2

def dual (y : V → ℤ) := P.G.L.sum y + P.G.R.sum y

def certificate (E : Finset (V × V)) (y : V → ℤ) :=
  Bipartite.Valid P.G E ∧ E.card = P.G.L.card ∧
  (∀ l ∈ P.G.L, ∀ r ∈ P.G.R, y l + y r ≤ P.w l r) ∧
  (∀ e ∈ E, y e.1 + y e.2 = P.w e.1 e.2)

instance (E : Finset (V × V)) (y : V → ℤ) : Decidable (certificate P E y) := by
  unfold certificate
  infer_instance

def check (E : Finset (V × V)) (y : V → ℤ) := decide (certificate P E y)

theorem check_sound {E : Finset (V × V)} {y : V → ℤ} (h : check P E y = true) :
    (∃ M : Matching V P.G, M.edges = E ∧ P.model.Optimal M) ∧
      P.model.Feasible (labels y) ∧ primal P E = dual P y := by
  obtain ⟨hE,hs,hf,ht⟩ := of_decide_eq_true h
  let M : Matching V P.G := ⟨E,hE.1,hE.2.1,hE.2.2⟩
  have ok : P.model.Feasible (labels y) := by
    intro l hl r hr
    change ↑(y l) + (y r : ℝ) ≤ ↑(P.w l r)
    exact_mod_cast hf l hl r hr
  have tight : P.model.IsTightMatching (labels y) M := by
    intro e he
    change ↑(y e.1) + (y e.2 : ℝ) = ↑(P.w e.1 e.2)
    exact_mod_cast ht e he
  refine ⟨⟨M,rfl,perfect_tight_optimal P.model ok M hs tight⟩,ok,?_⟩
  have eq := perfect_potential_sum_eq P.model M hs (labels y)
  change ∑ e ∈ E, ((y e.1 : ℝ) + ↑(y e.2)) =
    (∑ i ∈ P.G.L, (y i : ℝ)) + ∑ i ∈ P.G.R, (y i : ℝ) at eq
  unfold primal dual
  rw [sum_congr rfl (fun e he => (ht e he).symm)]
  exact_mod_cast eq

structure State (P : Input V) where
  M : Matching V P.G
  y : V → ℤ
  feasible : P.model.Feasible (labels y)
  tight : P.model.IsTightMatching (labels y) M

def rowMinimum (l : V) : ℤ :=
  if hl : l ∈ P.G.L then
    (P.G.R.image (P.w l)).min' (image_nonempty.mpr (card_pos.mp
      (P.balanced ▸ card_pos.mpr ⟨l,hl⟩)))
  else 0

def start : State P where
  M := Matching.empty P.G
  y := rowMinimum P
  feasible := by
    intro l hl r hr
    have hn : r ∉ P.G.L := P.G.not_mem_L_of_mem_R hr
    change ↑(rowMinimum P l) + (rowMinimum P r : ℝ) ≤ ↑(P.w l r)
    change l ∈ P.G.L at hl
    simp [rowMinimum,hl,hn]
    exact min'_le _ _ (mem_image_of_mem _ hr)
  tight := by simp [IsTightMatching,Matching.empty]

theorem check_state (s : State P) (hs : s.M.Perfect) : check P s.M.edges s.y = true := by
  refine decide_eq_true ⟨⟨s.M.h_subset,s.M.h_unique_left,s.M.h_unique_right⟩,hs,?_,?_⟩
  · intro l hl r hr
    have h : (s.y l : ℝ) + ↑(s.y r) ≤ ↑(P.w l r) := s.feasible l hl r hr
    exact_mod_cast h
  · intro e he
    have h : (s.y e.1 : ℝ) + ↑(s.y e.2) = ↑(P.w e.1 e.2) := s.tight e he
    exact_mod_cast h

end CLRS.Experiments.Assignment
