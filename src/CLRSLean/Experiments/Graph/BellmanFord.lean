import CLRSLean.Experiments.Graph.Base

/-!
# Executable Bellman–Ford with a source-relative final scan

Each synchronous round shares a frozen copy of its input row. Each edge
(including an edge from an unreachable vertex) costs one visit in every
round and in the final check, even when the result is failure.
-/

namespace CLRS.Experiments.Graph

open CLRS.Chapter24 WeightedGraph
attribute [-instance] Int.instConditionallyCompleteLinearOrder

variable {V : Type} [Fintype V] [DecidableEq V] {n : Nat}

namespace BF

def scan (g : Network V) (prev : Row V) : List (V × V) → Row V → Row V × Nat
  | [], out => (out,0)
  | (u,v)::es, out =>
    let next := improve (out v) (prev u) (g.weight u v) v
    let rest := scan g prev es (Function.update out v next)
    (rest.1,rest.2+1)

omit [Fintype V] in
theorem visits (g : Network V) (prev : Row V) (es : List (V × V)) (out : Row V) :
    (scan g prev es out).2 = es.length := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih => simp [scan, ih]

omit [Fintype V] in
theorem scan_le (g : Network V) (prev : Row V) (es : List (V × V)) (out : Row V)
    (z : V) (a : WithTop ℝ) :
    a ≤ value (scan g prev es out).1 z ↔ a ≤ value out z ∧
    ∀ u, (u,z) ∈ es → a ≤ value prev u + ↑(g.weight u z : ℝ) := by
  induction es generalizing out with
  | nil => simp [scan]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [scan,ih]
    by_cases hv : v = z
    · subst v
      simp [value, improve_cost, or_imp, forall_and, and_assoc]
    · simp [value,Ne.symm hv]

theorem scan_all (g : Network V) (prev : Row V) :
    value (scan g prev g.edges prev).1 = g.model.relaxStep (value prev) := by
  funext z
  apply eq_of_forall_le_iff
  intro a
  simp [scan_le,relaxStep, Finset.le_inf_iff,Network.model]

structure Pass (V : Type) where
  row : Row V
  frames : List (List (Option Int))
  visits : Nat

def rounds (g : Network V) (vs : List V) (s : V) : Nat → Pass V
  | 0 => ⟨initial s, [vs.map fun v => (initial s v).cost], 0⟩
  | k + 1 =>
    let p := rounds g vs s k
    let q := scan g p.row g.edges p.row
    let r := cache vs q.1
    ⟨r, p.frames ++ [vs.map fun v => (show Option Int from (r v).cost)], p.visits + q.2⟩

theorem rounds_value (g : Network V) (vs : List V) (hall : ∀ v, v ∈ vs) (s : V) (k : Nat) :
    value (rounds g vs s k).row = g.model.relaxDist s k := by
  induction k with
  | zero =>
    funext z
    simp [rounds, value, initial]
    split <;> simp
  | succ k ih =>
    have hc (r : Row V) : cache vs r = r := funext fun v => cache_get _ _ _ (hall v)
    simp only [rounds, hc, scan_all, ih, relaxDist_succ_eq]

/-- Traverse the whole final scan so the count is independent of the first
violating edge, as it is for the chapter's real-valued execution. -/
def inspect (g : Network V) (r : Row V) : List (V × V) → Bool × Nat
  | [] => (true,0)
  | (u,v)::es =>
    let tail := inspect g r es
    (decide ((r v).cost ≤ (r u).cost + ↑(g.weight u v)) && tail.1,tail.2+1)

omit [Fintype V] [DecidableEq V] in
theorem inspect_count (g : Network V) (r : Row V) (es : List (V × V)) :
    (inspect g r es).2 = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [inspect, ih]

theorem inspect_iff (g : Network V) (r : Row V) (es : List (V × V)) :
    (inspect g r es).1 ↔ ∀ e ∈ es,
      value r e.2 ≤ value r e.1 + ↑(g.model.w e.1 e.2) := by
  induction es with
  | nil => simp [inspect]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have h : value r v ≤ value r u + ↑(g.model.w u v) ↔
        (r v).cost ≤ (r u).cost + ↑(g.weight u v) := by
      unfold value
      change embed _ ≤ embed _ + ↑(g.weight u v : ℝ) ↔ _
      rw [← embed_add, embed_le]
    simp [inspect, ih, h]

def run (g : Network V) (vs : List V) (s : V) : Option (Pass V) × Nat :=
  let p := rounds g vs s (vs.length - 1)
  let check := inspect g p.row g.edges
  (if check.1 then some p else none,p.visits + check.2)

omit [Fintype V] in
theorem run_count (g : Network V) (vs : List V) (s : V) (hs : s ∈ vs) :
    (run g vs s).2 = vs.length * g.edges.length := by
  have h (k : Nat) : (rounds g vs s k).visits = k * g.edges.length := by
    induction k with
    | zero => simp [rounds]
    | succ k ih => simp [rounds, visits, ih, Nat.succ_mul]
  have hp := List.length_pos_of_mem hs
  simp only [run, h, inspect_count, ← Nat.succ_mul, show (vs.length-1).succ = vs.length by omega]

theorem run_refines (g : Network V) (vs : List V) (hall : ∀ v, v ∈ vs)
    (hlen : vs.length = Fintype.card V) (s : V) :
    (run g vs s).1.map (fun p => value p.row) = g.model.bellmanFord s := by
  have hval : value (rounds g vs s (vs.length - 1)).row = g.model.shortestDist s := by
    rw [rounds_value _ _ hall, hlen]
    rfl
  have htest : (inspect g (rounds g vs s (vs.length - 1)).row g.edges).1 ↔
      ¬g.model.ReachableNegativeCycle s := by
    rw [inspect_iff, hval, ← BellmanFord.final_check_iff, BellmanFord.check_iff]
    simp [Network.model]
  simp only [run]
  split
  · next h =>
    exact ((g.model.bellmanFord_eq_some_iff _ _).mpr ⟨htest.mp h,hval⟩).symm
  · next h =>
    exact ((g.model.bellmanFord_eq_none_iff _).mpr (by tauto)).symm

end BF

def bellmanFordRun (g : Network (Fin n)) (s : Fin n) : Option (Run n) × Nat :=
  let res := BF.run g (List.finRange n) s
  (res.1.map (fun p => ⟨p.row,p.frames,[],res.2⟩),res.2)

theorem bellmanFordRun_count (g : Network (Fin n)) (s : Fin n) :
    (bellmanFordRun g s).2 = n * g.edges.length := by
  simp [bellmanFordRun, BF.run_count _ _ _ (List.mem_finRange _)]

theorem bellmanFordRun_correct (g : Network (Fin n)) (s : Fin n) :
    ((bellmanFordRun g s).1 = none ↔ g.model.ReachableNegativeCycle s) ∧
    ∀ r, (bellmanFordRun g s).1 = some r →
      r.work = n * g.edges.length ∧ ∀ v, g.model.IsShortestDist s v (value r.row v) := by
  have h := BF.run_refines g (List.finRange n) List.mem_finRange (by simp) s
  constructor
  · rw [← bellmanFord_eq_none_iff, ← h]
    simp [bellmanFordRun]
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [hp, Option.map_some] at h
    obtain ⟨hnc,he⟩ := (g.model.bellmanFord_eq_some_iff _ _).mp h.symm
    refine ⟨bellmanFordRun_count g s, fun v => ?_⟩
    change g.model.IsShortestDist s v (value p.row v)
    rw [he]
    exact g.model.relaxDist_isShortestDist_from s hnc v

/-- Outer failure means invalid input. Inner failure means a reachable
negative cycle. -/
def bellmanFord (n source : Nat) (edges : List Edge) : Option (Option (Run n)) := do
  let g ← parse n edges
  if h : source < n then return (bellmanFordRun g ⟨source,h⟩).1 else none

theorem bellmanFord_correct {source : Nat} {es : List Edge} {out : Option (Run n)}
    (ok : bellmanFord n source es = some out) :
    ∃ (g : Network (Fin n)) (hs : source < n), parse n es = some g ∧
      (out = none ↔ g.model.ReachableNegativeCycle ⟨source,hs⟩) ∧
      ∀ r, out = some r → r.work = n * g.edges.length ∧
      ∀ v, g.model.IsShortestDist ⟨source,hs⟩ v (value r.row v) := by
  unfold bellmanFord at ok
  cases hp : parse n es with
  | none => simp [hp] at ok
  | some g =>
    simp only [hp, Option.bind_eq_bind, Option.bind, Option.pure_def] at ok
    split at ok
    · next hs =>
      cases ok
      exact ⟨g,hs,rfl,bellmanFordRun_correct g _⟩
    · contradiction

end CLRS.Experiments.Graph
