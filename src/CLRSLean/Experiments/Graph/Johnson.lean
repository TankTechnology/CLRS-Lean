import CLRSLean.Experiments.Graph.Dijkstra
import CLRSLean.Experiments.Graph.BellmanFord

/-!
# Johnson's algorithm with integer potentials

The extra source is represented by {lit}`none`. A global negative cycle
prevents the Dijkstra phase. Otherwise one materialized Dijkstra result is
shared across the columns of each output row.
-/

namespace CLRS.Experiments.Graph

open CLRS.Chapter24 WeightedGraph

variable {n : Nat}

namespace Johnson

def vertices (n : Nat) := none :: (List.finRange n).map some

def augment (g : Network (Fin n)) : Network (Option (Fin n)) where
  edges := (List.finRange n).map (fun v => (none,some v)) ++
    g.edges.map (fun (u,v) => (some u,some v))
  weight
    | some u,some v => g.weight u v
    | _,_ => 0

theorem augment_model (g : Network (Fin n)) :
    (augment g).model = g.model.johnsonAugmentedGraph := by
  unfold Network.model johnsonAugmentedGraph
  congr 1
  · ext ⟨u,v⟩
    cases u <;> cases v <;> simp [augment]
  · funext u v
    cases u <;> cases v <;> simp [augment]

def potential (p : BF.Pass (Option (Fin n))) (v : Fin n) : Int :=
  WithTop.untopD 0 (p.row (some v)).cost

def adjust (g : Network (Fin n)) (h : Fin n → Int) : Network (Fin n) :=
  ⟨g.edges, fun u v => g.weight u v + h u - h v⟩

theorem adjust_model (g : Network (Fin n)) (h : Fin n → Int) :
    (adjust g h).model = g.model.reweightedGraph (fun u => (h u : ℝ)) := by
  unfold Network.model reweightedGraph
  congr 1
  funext u v
  simp [adjust,reweightedWeight]

theorem potential_refines (g : Network (Fin n)) :
    (BF.run (augment g) (vertices n) none).1.map (fun p => value p.row) =
      g.model.johnsonAugmentedGraph.bellmanFord none := by
  rw [BF.run_refines, augment_model]
  · intro v
    cases v <;> simp [vertices]
  · simp [vertices]

theorem potential_correct (g : Network (Fin n)) (p : BF.Pass (Option (Fin n)))
    (hp : (BF.run (augment g) (vertices n) none).1 = some p) :
    (adjust g (potential p)).model.Nonneg := by
  have he := potential_refines g
  rw [hp, Option.map_some] at he
  have hnc : g.model.NoNegCycle := by
    by_contra h
    rw [(g.model.johnson_bellmanFord_eq_none_iff).mpr h] at he
    contradiction
  have hv := ((g.model.johnsonAugmentedGraph.bellmanFord_eq_some_iff _ _).mp he.symm).2
  have hh : (fun u => (potential p u : ℝ)) = g.model.johnsonPotential hnc := by
    rw [← g.model.potentialOf_eq hnc, ← hv]
    funext v
    simp only [potential, potentialOf, value]
    cases (p.row (some v)).cost using WithTop.recTopCoe <;> simp
  rw [adjust_model, hh]
  exact g.model.johnsonReweightedNonneg hnc

def restore (d : Distance) (a b : Int) : Distance := d + ↑(b-a)

theorem restore_eq (d : Distance) (a b : Int) :
    embed (restore d a b) + ↑(a : ℝ) - ↑(b : ℝ) = embed d := by
  cases d using WithTop.recTopCoe
  · simp [restore]
  · next z =>
    rw [restore, ← WithTop.coe_add, embed_coe, embed_coe, ← WithTop.coe_add,
      Int.cast_add, Int.cast_sub, show (z : ℝ) + (b-a) + a = z + b by ring]
    simp

def rows (g : Network (Fin n)) (h : Fin n → Int) : Vector (Run n) n :=
  Vector.ofFn (dijkstraRun (adjust g h))

def matrix (g : Network (Fin n)) (h : Fin n → Int) : List (List (Option Int)) × Nat :=
  let rs := rows g h
  (List.ofFn fun u => List.ofFn fun v =>
      (show Option Int from restore ((rs.get u).row v).cost (h u) (h v)),
    (List.ofFn fun u => (rs.get u).work).sum)

theorem matrix_work (g : Network (Fin n)) (h : Fin n → Int) :
    (matrix g h).2 = n * (n*n) := by
  have he : (fun u => ((rows g h).get u).work) = fun _ : Fin n => n*n := by
    funext u
    simp only [rows, Vector.get_ofFn]
    exact (dijkstraRun_count _ _).1
  simp [matrix, he, List.ofFn_const]

def Valid (g : Network (Fin n)) (m : List (List (Option Int))) : Prop :=
  m.length = n ∧ ∀ u : Fin n, ∃ row, m[u.val]? = some row ∧ row.length = n ∧
    ∀ v : Fin n, ∃ d : Option Int, row[v.val]? = some d ∧ g.model.IsShortestDist u v (embed d)

theorem matrix_correct (g : Network (Fin n)) (h : Fin n → Int)
    (hh : (adjust g h).model.Nonneg) : Valid g (matrix g h).1 := by
  refine ⟨by simp [matrix], fun u => ?_⟩
  simp only [matrix, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte, Option.some.injEq,
    exists_eq_left', List.length_ofFn, true_and, rows, Vector.get_ofFn]
  intro v
  have hv := dijkstraRun_correct (adjust g h) u v hh
  rw [adjust_model] at hv
  apply (g.model.reweighted_isShortestDist (fun x => (h x : ℝ)) u v _).mp
  rw [restore_eq]
  exact hv

end Johnson
open Johnson

def johnsonRun (g : Network (Fin n)) : Option (List (List (Option Int))) × Nat :=
  let aug := BF.run (augment g) (vertices n) none
  match aug.1 with
  | none => (none,aug.2)
  | some p =>
    let m := matrix g (potential p)
    (some m.1,aug.2 + m.2)

/-- The accounting unit combines augmented edge visits with dense Dijkstra
target probes. No probes are charged after a failed potential phase. -/
theorem johnsonRun_count (g : Network (Fin n)) :
    (johnsonRun g).2 = (n+1) * (n+g.edges.length) +
      if (johnsonRun g).1.isSome then n*(n*n) else 0 := by
  have ha := BF.run_count (augment g) (vertices n) none (by simp [vertices])
  cases hp : (BF.run (augment g) (vertices n) none).1 <;>
    simp only [johnsonRun,hp,ha] <;> simp [matrix_work,vertices,augment]

theorem johnsonRun_correct (g : Network (Fin n)) :
    ((johnsonRun g).1 = none ↔ ¬g.model.NoNegCycle) ∧
    ∀ m, (johnsonRun g).1 = some m → Valid g m := by
  have he := potential_refines g
  rw [← johnson_bellmanFord_eq_none_iff, ← he]
  simp only [johnsonRun]
  split
  · next hp => simp [hp]
  · next p hp =>
    simp [hp]
    exact matrix_correct _ _ (potential_correct _ _ hp)

def johnson (n : Nat) (edges : List Edge) : Option (Option (List (List (Option Int)))) :=
  (parse n edges).map fun g => (johnsonRun g).1

theorem johnson_correct {es : List Edge} {out : Option (List (List (Option Int)))}
    (ok : johnson n es = some out) :
    ∃ g, parse n es = some g ∧ (out = none ↔ ¬g.model.NoNegCycle) ∧
      ∀ m, out = some m → Valid g m := by
  obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨g,hg,johnsonRun_correct g⟩

end CLRS.Experiments.Graph
