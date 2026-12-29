import CLRSLean.FourthEdition.Chapter_22.Section_22_2_SSSP_In_DAGs
import CLRSLean.FourthEdition.Chapter_22.Section_22_5_Shortest_Path_Properties

/-!
# 22.1. Bellman–Ford with a final edge scan

Each synchronous round reads a fixed vector and updates a second vector. A
strict improvement stores the edge's destination on the reversed walk from
the previous round. The final scan checks every edge, including those in
components outside the source's reach. An infinite tail estimate can never
witness an improvement.

The counter measures edge visits, including the final scan on either outcome.
Real comparisons and the indexing equivalence for an abstract finite vertex
type are classical. The count excludes initialization, enumeration, allocation
and conversion of reversed walks to forward paths.
-/

noncomputable section

namespace CLRS.Chapter24.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

namespace BellmanFord

/-- A finite label stores its realizing walk in reverse order. -/
structure Label (V : Type*) where
  distance : WithTop ℝ
  route : List V

abbrev Row (V : Type*) [Fintype V] := Vector (Label V) (Fintype.card V)

def read (row : Row V) (u : V) : Label V :=
  row[(Fintype.equivFin V u).val]

def write (row : Row V) (u : V) (x : Label V) : Row V :=
  row.set (Fintype.equivFin V u).val x

theorem read_write (row : Row V) (u : V) (x : Label V) (v : V) :
    read (write row u x) v = if u = v then x else read row v := by
  simp [read, write, Vector.getElem_set, Fin.val_inj]

def init (s : V) : Row V :=
  Vector.ofFn fun i =>
    if (Fintype.equivFin V).symm i = s then ⟨0, [s]⟩ else ⟨⊤, []⟩

theorem read_init (s v : V) :
    read (init s) v = if v = s then ⟨0, [s]⟩ else ⟨⊤, []⟩ := by
  simp [read, init]

def improve (prev out : Row V) (u v : V) : Row V :=
  let candidate := (read prev u).distance + (G.w u v : WithTop ℝ)
  if candidate < (read out v).distance then
    write out v ⟨candidate, v :: (read prev u).route⟩
  else out

theorem read_improve (prev out : Row V) (u v z : V) :
    (read (improve G prev out u v) z).distance =
      if v = z then min (read out z).distance ((read prev u).distance + (G.w u z : WithTop ℝ))
      else (read out z).distance := by
  unfold improve
  dsimp only
  split_ifs with h heq heq
  · subst z
    simp [read_write, min_eq_right h.le]
  · simp [read_write, heq]
  · subst z
    exact (min_eq_left (le_of_not_gt h)).symm
  · rfl

/-- One pass over an arbitrary list of edges, counting visits in the traversal. -/
def scan (prev : Row V) : List (V × V) → Row V → Row V × ℕ
  | [], out => (out, 0)
  | (u, v) :: es, out =>
    let rest := scan prev es (improve G prev out u v)
    (rest.1, rest.2 + 1)

theorem scan_visits (prev : Row V) (es : List (V × V)) (out : Row V) :
    (scan G prev es out).2 = es.length := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih => simp [scan, ih]

theorem scan_le_iff (prev : Row V) (es : List (V × V)) (out : Row V) (z : V)
    (a : WithTop ℝ) :
    a ≤ (read (scan G prev es out).1 z).distance ↔
      a ≤ (read out z).distance ∧
      ∀ u, (u, z) ∈ es → a ≤ (read prev u).distance + (G.w u z : WithTop ℝ) := by
  induction es generalizing out with
  | nil => simp [scan]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [scan, ih, read_improve]
    by_cases heq : v = z
    · subst v
      simp [or_imp, forall_and, and_assoc]
    · simp [heq, Ne.symm heq]

def distances (row : Row V) (v : V) := (read row v).distance

/-- Scanning all edges implements the pointwise predecessor minimum. -/
theorem scan_all (prev : Row V) :
    distances (scan G prev G.edges.toList prev).1 = G.relaxStep (distances prev) := by
  funext z
  apply eq_of_forall_le_iff
  intro a
  simp [distances, scan_le_iff, relaxStep, Finset.le_inf_iff]

def rounds (s : V) : ℕ → Row V × ℕ
  | 0 => (init s, 0)
  | k + 1 =>
    let prev := rounds s k
    let next := scan G prev.1 G.edges.toList prev.1
    (next.1, prev.2 + next.2)

theorem rounds_visits (s : V) (k : ℕ) :
    (rounds G s k).2 = k * G.edges.card := by
  induction k with
  | zero => simp [rounds]
  | succ k ih => simp [rounds, ih, scan_visits, Nat.succ_mul]

theorem rounds_distances (s : V) (k : ℕ) :
    distances (rounds G s k).1 = G.relaxDist s k := by
  induction k with
  | zero =>
    funext z
    simp [rounds, distances, read_init]
    split <;> rfl
  | succ k ih => simp only [rounds, scan_all, ih, relaxDist_succ_eq]


/-- Ties keep the earlier witness. Hence every strictly shorter walk has
strictly larger weight, even before the final test for negative cycles. -/
def Valid (s : V) (k : ℕ) (row : Row V) : Prop :=
  ∀ u, (read row u).distance ≠ ⊤ →
    let p := (read row u).route.reverse
    G.IsWalkFrom s u p ∧ p.length ≤ k + 1 ∧
    (walkWeight G.w p : WithTop ℝ) = (read row u).distance ∧
    ∀ q, G.IsWalkFrom s u q → q.length < p.length →
      (read row u).distance < (walkWeight G.w q : WithTop ℝ)

theorem init_valid (s : V) : Valid G s 0 (init s) := by
  intro u
  rw [read_init]
  split
  · subst u
    intro _
    refine ⟨⟨by simp, rfl, rfl⟩, by simp, by simp, ?_⟩
    intro q hq hlen
    exact absurd (List.length_eq_zero_iff.mp (by simpa using hlen)) hq.ne_nil
  · exact fun h => (h rfl).elim

/-- During a pass the output only improves, so any strictly better candidate
has no equally good shorter walk from a previous pass. -/
theorem scan_valid (s : V) (k : ℕ) (prev : Row V)
    (hp : Valid G s k prev) (hd : distances prev = G.relaxDist s k)
    (es : List (V × V)) (hes : ∀ e ∈ es, e ∈ G.edges) (out : Row V)
    (ho : Valid G s (k + 1) out) (hle : ∀ z, distances out z ≤ distances prev z) :
    Valid G s (k + 1) (scan G prev es out).1 := by
  induction es generalizing out with
  | nil => exact ho
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    refine ih (fun e he => hes e (List.mem_cons_of_mem _ he)) _ ?_ ?_
    · unfold improve
      dsimp only
      split
      case isFalse => exact ho
      case isTrue h =>
        intro z
        rw [read_write]
        split
        case isFalse => exact ho z
        case isTrue =>
          subst z
          intro _
          have hfin : (read prev u).distance ≠ ⊤ := by
            intro ht
            rw [ht, top_add] at h
            exact not_lt_of_ge le_top h
          obtain ⟨hwalk, hlen, hw, _⟩ := hp u hfin
          have hlast : (read prev u).route.reverse.getLast hwalk.ne_nil = u := by
            exact Option.some.inj ((List.getLast?_eq_some_getLast hwalk.ne_nil).symm.trans
              hwalk.last)
          dsimp only
          rw [List.reverse_cons]
          refine ⟨IsWalkFrom.append_edge G hwalk (hes (u,v) (by simp)), ?_, ?_, ?_⟩
          · simpa using hlen
          · rw [walkWeight_append_singleton _ _ hwalk.ne_nil, hlast, WithTop.coe_add, hw]
          · intro q hq hshort
            have hlen' : q.length ≤ k + 1 := by
              rw [List.length_append, List.length_singleton] at hshort
              omega
            apply lt_of_lt_of_le h
            refine (hle v).trans ?_
            rw [hd]
            exact G.relaxDist_le_walkWeight s k v q hq hlen'
    · intro z
      apply le_trans _ (hle z)
      simp only [distances, read_improve]
      split
      · exact min_le_left _ _
      · exact le_rfl

theorem rounds_valid (s : V) (k : ℕ) : Valid G s k (rounds G s k).1 := by
  induction k with
  | zero => exact init_valid G s
  | succ k ih =>
    refine scan_valid G s k _ ih (rounds_distances G s k) _ (by simp) _ ?_ (fun _ => le_rfl)
    intro u h
    obtain ⟨hp, hlen, hw, hmin⟩ := ih u h
    exact ⟨hp, Nat.le_succ_of_le hlen, hw, hmin⟩


/-- Check all inequalities in a separate traversal. -/
def check (d : V → WithTop ℝ) : List (V × V) → Bool × ℕ
  | [] => (true, 0)
  | (u, v) :: es =>
    let rest := check d es
    (decide (d v ≤ d u + (G.w u v : WithTop ℝ)) && rest.1, rest.2 + 1)

theorem check_visits (d : V → WithTop ℝ) (es : List (V × V)) :
    (check G d es).2 = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [check, ih]

theorem check_iff (d : V → WithTop ℝ) (es : List (V × V)) :
    (check G d es).1 = true ↔
    ∀ e ∈ es, d e.2 ≤ d e.1 + (G.w e.1 e.2 : WithTop ℝ) := by
  induction es with
  | nil => simp [check]
  | cons e es ih => simp [check, ih]

theorem final_check_iff (s : V) :
    (check G (G.shortestDist s) G.edges.toList).1 = true ↔ ¬ G.ReachableNegativeCycle s := by
  rw [check_iff]
  simp only [Finset.mem_toList, Prod.forall]
  constructor
  · intro h
    rintro ⟨x,p,c,hp,hc,hneg⟩
    have hsrc : G.shortestDist s s ≤ 0 := by
      simpa [shortestDist] using G.relaxDist_le_walkWeight s (Fintype.card V - 1) s [s]
        ⟨by simp, rfl, rfl⟩ (by simp)
    have hfin : G.shortestDist s x ≠ ⊤ := by
      have hle := G.le_add_walkWeight_of_respects h p s x hp
      have hb : G.shortestDist s x ≤ (walkWeight G.w p : WithTop ℝ) :=
        hle.trans (by simpa using add_le_add_left hsrc (walkWeight G.w p : WithTop ℝ))
      exact ne_of_lt (hb.trans_lt (WithTop.coe_lt_top _))
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hcyc := G.le_add_walkWeight_of_respects h c x x hc
    rw [← hr, ← WithTop.coe_add, WithTop.coe_le_coe] at hcyc
    linarith
  · intro hnc u v huv
    refine le_trans ?_ (G.relaxStep_le_pred (d := G.shortestDist s) huv)
    change G.shortestDist s v ≤ G.relaxDist s (Fintype.card V - 1 + 1) v
    rcases G.exists_walk_of_relaxDist s (Fintype.card V - 1 + 1) v with ht | ⟨p,hp,_,hw⟩
    · rw [ht]
      exact le_top
    · rw [← hw]
      exact (G.relaxDist_isShortestDist_from s hnc v).1 p hp

def run (s : V) : Option (Row V) × ℕ :=
  let table := rounds G s (Fintype.card V - 1)
  let final := check G (distances table.1) G.edges.toList
  (if final.1 then some table.1 else none, table.2 + final.2)

open Classical in
theorem run_result (s : V) :
    (run G s).1 =
      if _ : G.ReachableNegativeCycle s then none
      else some (rounds G s (Fintype.card V - 1)).1 := by
  simp only [run, rounds_distances, ← show G.shortestDist s =
    G.relaxDist s (Fintype.card V - 1) from rfl, final_check_iff]
  split <;> simp_all

end BellmanFord

open BellmanFord

/-- Bellman–Ford returns the final distance table on success and counts all
edge visits, whether or not a negative cycle is detected. -/
def bellmanFordWithCost (s : V) : Option (V → WithTop ℝ) × ℕ :=
  let r := run G s
  (r.1.map distances, r.2)

def bellmanFord (s : V) := (G.bellmanFordWithCost s).1

/-- Read the path saved at a vertex. Missing entries denote unreachable vertices.
An outer failure denotes a reachable negative cycle. -/
def bellmanFordPaths (s : V) : Option (V → Option (List V)) :=
  (run G s).1.map fun row v =>
    if (read row v).distance = ⊤ then none else some (read row v).route.reverse

theorem bellmanFordWithCost_edgeVisits (s : V) :
    (G.bellmanFordWithCost s).2 = Fintype.card V * G.edges.card := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  simp only [bellmanFordWithCost, run, rounds_visits, check_visits, Finset.length_toList]
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hcard]

theorem bellmanFord_eq_none_iff (s : V) :
    G.bellmanFord s = none ↔ G.ReachableNegativeCycle s := by
  classical
  simp [bellmanFord, bellmanFordWithCost, run_result]

theorem bellmanFord_eq_some_iff (s : V) (d : V → WithTop ℝ) :
    G.bellmanFord s = some d ↔ ¬ G.ReachableNegativeCycle s ∧ d = G.shortestDist s := by
  classical
  by_cases h : G.ReachableNegativeCycle s <;>
    simp [bellmanFord, bellmanFordWithCost, run_result, h, rounds_distances, eq_comm]
  rfl

theorem bellmanFord_eq_none_iff_of_reaches_all (s : V)
    (hall : ∀ v, ∃ p, G.IsWalkFrom s v p) :
    G.bellmanFord s = none ↔ ¬ G.NoNegCycle := by
  rw [bellmanFord_eq_none_iff]
  constructor
  · exact fun h hnc => NoNegCycle.not_reachable G hnc h
  · intro h
    by_contra hn
    apply h
    intro x c hc
    obtain ⟨p,hp⟩ := hall x
    exact le_of_not_gt fun hneg => hn ⟨x,p,c,hp,hc,hneg⟩


/-- The actual saved route at every finite entry is simple. A repeated
vertex would permit deleting a reachable nonnegative cycle, contradicting
the strict-improvement rule for storing a longer path. -/
theorem bellmanFordPaths_spec {s : V} {d : V → WithTop ℝ}
    (h : G.bellmanFord s = some d) :
    ∃ paths, G.bellmanFordPaths s = some paths ∧ ∀ v,
      (paths v = none ↔ d v = ⊤) ∧
      ∀ p, paths v = some p → G.IsWalkFrom s v p ∧ p.Nodup ∧
        (walkWeight G.w p : WithTop ℝ) = d v := by
  classical
  obtain ⟨hnc, rfl⟩ := (G.bellmanFord_eq_some_iff s d).mp h
  unfold bellmanFordPaths
  rw [run_result, dif_neg hnc, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  intro v
  let k := Fintype.card V - 1
  let row := (rounds G s k).1
  have hd : G.shortestDist s v = (read row v).distance :=
    congrFun (rounds_distances G s k).symm v
  rw [hd]
  by_cases hv : (read row v).distance = ⊤
  · simp [hv]
    exact hv
  rw [if_neg hv]
  refine ⟨by simp [hv], ?_⟩
  rintro p hp
  obtain rfl := (Option.some.inj hp).symm
  obtain ⟨hwalk, hlen, hw, hstrict⟩ := rounds_valid G s k v hv
  refine ⟨hwalk, ?_, hw⟩
  obtain ⟨q,hq,hnd,hle,hshort⟩ := G.exists_simple_le_shorter_from s hnc v _ _ hlen hwalk
  rcases hshort with rfl | hlt
  · exact hnd
  · have hbad := hstrict q hq hlt
    rw [← hw, WithTop.coe_lt_coe] at hbad
    exact (not_lt_of_ge hle hbad).elim

/-- On success the output is exact on all vertices. Finite distances are
attained by simple paths and infinity precisely characterizes unreachability. -/
theorem bellmanFord_success_spec {s : V} {d : V → WithTop ℝ}
    (h : G.bellmanFord s = some d) (v : V) :
    G.IsShortestDist s v (d v) ∧ (d v = ⊤ ↔ ¬ ∃ p, G.IsWalkFrom s v p) ∧
    (d v ≠ ⊤ → ∃ p, G.IsWalkFrom s v p ∧ p.Nodup ∧
      (walkWeight G.w p : WithTop ℝ) = d v) := by
  obtain ⟨paths, _, hpaths⟩ := G.bellmanFordPaths_spec h
  have hs : G.IsShortestDist s v (d v) := by
    obtain ⟨hnc,rfl⟩ := (G.bellmanFord_eq_some_iff s d).mp h
    exact G.relaxDist_isShortestDist_from s hnc v
  refine ⟨hs, ⟨?_, ?_⟩, ?_⟩
  · rintro ht ⟨p,hp⟩
    exact (ne_of_lt ((hs.1 p hp).trans_lt (WithTop.coe_lt_top _))) ht
  · intro hn
    rcases hs.2 with ht | ⟨p,hp,_⟩
    · exact ht
    · exact (hn ⟨p,hp⟩).elim
  · intro hfin
    obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (mt (hpaths v).1.mp hfin)
    exact ⟨p,(hpaths v).2 p hp⟩

end CLRS.Chapter24.WeightedGraph
