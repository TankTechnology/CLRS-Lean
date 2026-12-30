import CLRSLean.FourthEdition.Chapter_23.Section_23_3_Johnsons_Algorithm.Sparse

/-!
# Exact integer inputs for the shortest path experiments

A finite arc list supplies the same vertices and weights to the executable
algorithm and the real-valued book specification. A label stores the route in
forward order. The value {lit}`none` in the reader denotes positive infinity.
-/

namespace CLRS.Experiments.Graph

open CLRS.Chapter24 WeightedGraph

-- Prefer the computable linear order on integers for the executable code.
attribute [-instance] Int.instConditionallyCompleteLinearOrder

variable {V : Type} [Fintype V] [DecidableEq V] {n : Nat}

structure Network (V : Type) where
  edges : List (V × V)
  weight : V → V → Int

noncomputable def Network.model (g : Network V) : WeightedGraph V where
  edges := g.edges.toFinset
  w u v := g.weight u v

@[simp] theorem Network.edge (g : Network V) (u v : V) :
    (u,v) ∈ g.model.edges ↔ (u,v) ∈ g.edges := List.mem_toFinset

abbrev Edge := Nat × Nat × Int

/-- Reject out-of-range endpoints and duplicate directed arcs. This keeps
the ordered-pair weight function unambiguous. Self-loops are allowed. -/
def parse (n : Nat) (es : List Edge) : Option (Network (Fin n)) := do
  let pairs ← es.mapM fun (u,v,_) => do
    if h : u < n ∧ v < n then pure (⟨u,h.1⟩,⟨v,h.2⟩) else none
  if pairs.Nodup then
    let prices := es.map fun (u,v,w) => ((u,v),w)
    return ⟨pairs, fun u v => (prices.lookup (u.val,v.val)).getD 0⟩
  else none

def Network.nonnegative (g : Network V) : Bool :=
  g.edges.all fun (u,v) => decide (0 ≤ g.weight u v)

theorem Network.nonnegative_iff (g : Network V) : g.nonnegative ↔ g.model.Nonneg := by
  simp [nonnegative, WeightedGraph.Nonneg, model]

abbrev Distance := WithTop Int

noncomputable def embed (d : Distance) : WithTop ℝ := WithTop.map (fun (z : Int) => (z : ℝ)) d

@[simp] theorem embed_top : embed ⊤ = ⊤ := rfl
@[simp] theorem embed_coe (z : Int) : embed ↑z = ↑(z : ℝ) := rfl
@[simp] theorem embed_zero : embed 0 = 0 := by
  change (((0 : Int) : ℝ) : WithTop ℝ) = 0
  simp

@[simp] theorem embed_le {a b : Distance} : embed a ≤ embed b ↔ a ≤ b := by
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> simp

@[simp] theorem embed_add (d : Distance) (w : Int) :
    embed (d + ↑w) = embed d + ↑(w : ℝ) := by
  cases d using WithTop.recTopCoe
  · simp
  · rw [← WithTop.coe_add, embed_coe, embed_coe, Int.cast_add, WithTop.coe_add]

structure Label (V : Type) where
  cost : Distance
  route : List V

abbrev Row (V : Type) := V → Label V

def initial (s v : V) : Label V :=
  if v = s then ⟨0,[s]⟩ else ⟨⊤,[]⟩

noncomputable def value (r : Row V) (v : V) := embed (r v).cost

/-- Ties retain the older route, including on zero-weight cycles. -/
def improve (old parent : Label V) (w : Int) (v : V) : Label V :=
  let d := parent.cost + ↑w
  if d < old.cost then ⟨d, parent.route ++ [v]⟩ else old

omit [Fintype V] [DecidableEq V] in
theorem improve_cost (old parent : Label V) (w : Int) (v : V) :
    embed (improve old parent w v).cost =
      min (embed old.cost) (embed parent.cost + ↑(w : ℝ)) := by
  rw [← embed_add]
  unfold improve
  dsimp only
  split
  · next h => exact (min_eq_right (embed_le.mpr h.le)).symm
  · next h => exact (min_eq_left (embed_le.mpr (le_of_not_gt h))).symm

/-- Use a materialized list so each round shares its predecessor's results. -/
def cache (vs : List V) (r : Row V) : Row V :=
  let table := vs.map fun v => (v, r v)
  fun v => (table.lookup v).getD ⟨⊤,[]⟩

omit [Fintype V] in
theorem cache_get (vs : List V) (r : Row V) (v : V) (h : v ∈ vs) : cache vs r v = r v := by
  induction vs with
  | nil => contradiction
  | cons u vs ih =>
    by_cases hu : v = u
    · subst u
      simp [cache]
    · simp only [List.mem_cons, hu, false_or] at h
      simpa [cache, List.lookup_cons, show (v == u) = false by simp [hu]] using ih h

/-- A successful run exposes its last row plus the intermediate distance
vectors and the order of Dijkstra settlements. -/
structure Run (n : Nat) where
  row : Row (Fin n)
  frames : List (List (Option Int))
  order : List Nat
  work : Nat

def snapshot (r : Row (Fin n)) := List.ofFn fun v => (show Option Int from (r v).cost)
def Run.distances (r : Run n) := snapshot r.row

def Run.paths (r : Run n) : List (Option (List Nat)) :=
  List.ofFn fun v => if (r.row v).cost = ⊤ then none else some ((r.row v).route.map Fin.val)

def Run.predecessors (r : Run n) : List (Option Nat) :=
  List.ofFn fun v => ((r.row v).route.reverse[1]?).map Fin.val

end CLRS.Experiments.Graph
