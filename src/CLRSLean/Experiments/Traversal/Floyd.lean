import CLRSLean.Experiments.Traversal.DAG
import CLRSLean.FourthEdition.Chapter_23.Section_23_2_Floyd_Warshall.NegativeCycle

/-!
# Integer Floyd–Warshall with witnesses

The matrix stores a route alongside each finite distance. A strict
improvement joins two routes at their common pivot. Negative self-loops
survive initialization. The final diagonal test ranges over all vertices,
including disconnected components. The count measures materialized pivot
updates. Route copying, initialization and the final check are separate.
-/

namespace CLRS.Experiments.Traversal

open CLRS.Experiments.Graph
open CLRS.Chapter24 WeightedGraph
attribute [-instance] Int.instConditionallyCompleteLinearOrder
variable {n : Nat}

namespace Floyd

abbrev Table (n : Nat) := Vector (Vector (Label (Fin n)) n) n
abbrev Matrix := List (List (Option Int))

def cells (f : Fin n → Fin n → Label (Fin n)) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def read (t : Table n) (i j : Fin n) := (t.get i).get j

@[simp] theorem read_cells (f : Fin n → Fin n → Label (Fin n)) (i j : Fin n) :
    read (cells f) i j = f i j := by simp [read,cells]

def display (t : Table n) : Matrix :=
  List.ofFn fun i => List.ofFn fun j => (show Option Int from (read t i j).cost)

def base (g : Network (Fin n)) (i j : Fin n) : Label (Fin n) :=
  if (i,j) ∈ g.edges then
    if i = j ∧ 0 ≤ g.weight i j then ⟨0,[i]⟩ else ⟨↑(g.weight i j),[i,j]⟩
  else initial i j

def via (old a b : Label (Fin n)) : Label (Fin n) :=
  if a.cost + b.cost < old.cost then
    ⟨a.cost + b.cost,a.route ++ b.route.tail⟩
  else old

def update (t : Table n) (k : Fin n) :=
  cells fun i j => via (read t i j) (read t i k) (read t k j)

structure Stage (n : Nat) where
  table : Table n
  frames : List Matrix
  work : Nat

def run (g : Network (Fin n)) : List (Fin n) → Stage n
  | [] =>
    let t := cells (base g)
    ⟨t,[display t],0⟩
  | k :: ks =>
    let r := run g ks
    let t := update r.table k
    let frame := display t
    ⟨t,r.frames ++ [frame],r.work + (frame.map List.length).sum⟩

/-- Matrix snapshots in increasing pivot order. The recurrence consumes
the list from the right, so the reversed tails are precisely the stages. -/
theorem frames (g : Network (Fin n)) (ks : List (Fin n)) :
    (run g ks).frames = ks.tails.reverse.map fun ps => display (run g ps).table := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change (run g ks).frames ++ [display (run g (k :: ks)).table] = _
    rw [ih,List.tails_cons,List.reverse_cons,List.map_append]
    rfl

theorem run_count (g : Network (Fin n)) (ks : List (Fin n)) :
    (run g ks).work = ks.length * (n*n) ∧ (run g ks).frames.length = ks.length + 1 := by
  have hw (t : Table n) : ((display t).map List.length).sum = n*n := by
    simp [display,List.map_ofFn, Function.comp_def,List.ofFn_const]
  induction ks with
  | nil => simp [run]
  | cons k ks ih => simp [run,ih,hw,Nat.succ_mul]

theorem base_value (g : Network (Fin n)) (i j : Fin n) :
    embed (base g i j).cost = g.model.cycleWeightMatrix i j := by
  have edge : g.model.Adj i j ↔ (i,j) ∈ g.edges := Network.edge g i j
  change embed _ = (if i = j then
    if g.model.Adj i j then min 0 ↑(g.weight i j : ℝ) else 0
    else if g.model.Adj i j then ↑(g.weight i j : ℝ) else ⊤)
  by_cases e : (i,j) ∈ g.edges
  · by_cases eq : i = j
    · subst j
      by_cases h : 0 ≤ g.weight i i
      · have h' : (0 : WithTop ℝ) ≤ ↑(g.weight i i : ℝ) := by exact_mod_cast h
        simp only [base,edge,e,if_true,true_and,h,embed_zero,min_eq_left h']
      · have h' : (↑(g.weight i i : ℝ) : WithTop ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
        simp only [base,edge,e,if_true,true_and,h,if_false,embed_coe,min_eq_right h']
    · simp only [base,edge,e,eq,if_true,if_false,false_and,embed_coe]
  · by_cases he : i = j
    · subst j; simp only [base,edge,e,if_true,if_false,initial,embed_zero]
    · simp only [base,edge,e,if_false,he,Ne.symm he,initial,embed_top]

theorem base_path (g : Network (Fin n)) (i j : Fin n) : Realizes g i (base g i) j := by
  simp only [Realizes,value,base,initial]
  split
  · next h =>
    split
    · next he =>
      obtain ⟨rfl,_⟩ := he
      exact Or.inr ⟨⟨by simp,rfl,rfl⟩,by simp⟩
    · exact Or.inr ⟨⟨by simpa [Adj] using h,rfl,by simp⟩,by simp [Network.model]⟩
  · split
    · next he => subst j; exact Or.inr ⟨⟨by simp,rfl,rfl⟩,by simp⟩
    · exact Or.inl rfl

theorem plus (a b : Distance) : embed (a+b) = embed a + embed b := by
  cases b using WithTop.recTopCoe
  · simp
  · exact embed_add _ _

theorem via_value (old a b : Label (Fin n)) :
    embed (via old a b).cost = min (embed old.cost) (embed a.cost + embed b.cost) := by
  rw [← plus]
  unfold via
  split
  · next h => exact (min_eq_right (embed_le.mpr h.le)).symm
  · next h => exact (min_eq_left (embed_le.mpr (le_of_not_gt h))).symm

theorem values (g : Network (Fin n)) (ks : List (Fin n)) (i j : Fin n) :
    embed (read (run g ks).table i j).cost = g.model.cycleD ks i j := by
  induction ks generalizing i j with
  | nil => simpa only [run,read_cells,cycleD,floydFrom] using base_value g i j
  | cons k ks ih =>
    simp only [run,update,read_cells,via_value,ih]
    rfl

theorem join (g : Network (Fin n)) {i k j : Fin n} {a b : List (Fin n)}
    (ha : g.model.IsWalkFrom i k a) (hb : g.model.IsWalkFrom k j b) :
    g.model.IsWalkFrom i j (a ++ b.tail) ∧
    walkWeight g.model.w (a ++ b.tail) = walkWeight g.model.w a + walkWeight g.model.w b := by
  obtain ⟨xs,rfl⟩ := List.getLast?_eq_some_iff.mp ha.last
  obtain ⟨ys,rfl⟩ := List.head?_eq_some_iff.mp hb.head
  rw [List.tail_cons]
  refine ⟨⟨ha.chain.append_overlap (l₃ := ys) hb.chain (by simp),?_,?_⟩,?_⟩
  · rw [List.head?_append_of_ne_nil _ ha.ne_nil]
    exact ha.head
  · rw [List.append_assoc,List.getLast?_append_of_ne_nil _ (by simp)]
    exact hb.last
  · rw [List.append_assoc]
    exact walkWeight_split _ _ _ _

theorem paths (g : Network (Fin n)) (ks : List (Fin n)) (i j : Fin n) :
    Realizes g i (read (run g ks).table i) j := by
  induction ks generalizing i j with
  | nil =>
    simpa only [Realizes,value,run,read_cells] using base_path g i j
  | cons k ks ih =>
    simp only [Realizes,value,run,update,read_cells,via]
    split
    · next h =>
      have ha := (ih i k).resolve_left (by intro e; simp [e] at h)
      have hb := (ih k j).resolve_left (by intro e; simp [e] at h)
      obtain ⟨hw,hcost⟩ := join g ha.1 hb.1
      exact Or.inr ⟨hw,by rw [hcost,WithTop.coe_add,ha.2,hb.2,plus]; rfl⟩
    · exact ih i j

def pivots (n : Nat) := (List.finRange n).reverse

def accepted (t : Table n) :=
  (List.finRange n).all fun i => decide (0 ≤ (read t i i).cost)

theorem good (g : Network (Fin n)) :
    accepted (run g (pivots n)).table ↔ ∀ i, 0 ≤ g.model.cycleD (pivots n) i i := by
  have ok (d : Distance) : 0 ≤ d ↔ 0 ≤ embed d := by rw [← embed_le,embed_zero]
  simp [accepted,List.all_eq_true,ok,values]

theorem lower (g : Network (Fin n)) (h : accepted (run g (pivots n)).table) (i j : Fin n)
    (p : List (Fin n)) (hw : g.model.IsWalkFrom i j p) :
    g.model.cycleD (pivots n) i j ≤ ↑(walkWeight g.model.w p) := by
  have hd := (good g).mp h
  let d := g.model.cycleD (pivots n) i
  have h0 : d i = 0 :=
    le_antisymm ((floydFrom_le_initial _ _ _ _).trans (cycleWeightMatrix_le_self _ _)) (hd i)
  have edge (a b : Fin n) (e : g.model.Adj a b) : d b ≤ d a + ↑(g.model.w a b) := by
    have tr := floydFrom_triangle _ (pivots n) hd a (by simp [pivots]) i b
    exact tr.trans (add_le_add le_rfl
      ((floydFrom_le_initial _ _ _ _).trans (cycleWeightMatrix_le_edge _ _ _ e)))
  simpa only [h0,zero_add] using g.model.le_add_walkWeight_of_respects edge p i j hw

theorem accepts_iff (g : Network (Fin n)) :
    accepted (run g (pivots n)).table ↔ g.model.NoNegCycle := by
  constructor
  · intro h i p hp
    have h0 := ((good g).mp h i).trans (lower g h i i p hp)
    exact_mod_cast h0
  · intro hn
    apply (good g).mpr
    intro i
    rw [← values]
    rcases paths g (pivots n) i i with ht|⟨hw,hv⟩
    · simp [ht]
    · unfold value at hv
      rw [← hv]
      exact_mod_cast hn _ _ hw

end Floyd

open Floyd

structure AllPairs (n : Nat) where
  stage : Stage n
  matrix : Option Matrix

def floyd (g : Network (Fin n)) : AllPairs n :=
  let r := run g (pivots n)
  ⟨r,if accepted r.table then some (display r.table) else none⟩

theorem floyd_count (g : Network (Fin n)) :
    (floyd g).stage.work = n*(n*n) ∧ (floyd g).stage.frames.length = n+1 := by
  simpa [floyd,pivots] using run_count g (pivots n)

theorem floyd_correct (g : Network (Fin n)) :
    ((floyd g).matrix = none ↔ ¬g.model.NoNegCycle) ∧
    (∀ m, (floyd g).matrix = some m → Johnson.Valid g m) ∧
    ∀ i j, Realizes g i (read (floyd g).stage.table i) j := by
  refine ⟨by simp [floyd,accepts_iff],?_, paths g (pivots n)⟩
  unfold floyd
  dsimp only
  split
  · next h =>
    intro m hm
    cases hm
    simp only [Johnson.Valid,display,List.length_ofFn, List.getElem?_ofFn, Fin.isLt,
      ↓reduceDIte, Option.some.injEq, exists_eq_left',true_and]
    intro i j
    constructor
    · intro p hp
      rw [values]
      exact lower g h _ _ _ hp
    · rcases paths g (pivots n) i j with ht|⟨hw,hv⟩
      · left; simp [ht]
      · exact Or.inr ⟨_,hw,hv⟩
  · simp

end CLRS.Experiments.Traversal
