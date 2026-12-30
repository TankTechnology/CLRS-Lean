import CLRSLean.Experiments.Traversal.BFS
import CLRSLean.FourthEdition.Chapter_22.Section_22_2_SSSP_In_DAGs

/-!
# Kahn elimination with outgoing-edge updates

The incoming sets allow deletion without recomputing any indegrees. The
deterministic search for the first source scans a prefix of the remaining
vertices. A failed scan certifies a cycle even in a disconnected component.
-/

namespace CLRS.Experiments.Traversal

open CLRS.Chapter22.Graph
open CLRS.Experiments.Graph
variable {n : Nat}
namespace Kahn

abbrev Table (n : Nat) := Fin n → Finset (Fin n)

def pick (p : Table n) : List (Fin n) → Option (Fin n) × Nat
  | [] => (none,0)
  | u :: us =>
    if p u = ∅ then (some u,1) else
    let r := pick p us
    (r.1,r.2+1)

theorem pick_spec (p : Table n) (xs : List (Fin n)) :
    (pick p xs).2 ≤ xs.length ∧
    ((pick p xs).1 = none → ∀ u ∈ xs, p u ≠ ∅) ∧
    ∀ u, (pick p xs).1 = some u → u ∈ xs ∧ p u = ∅ := by
  induction xs with
  | nil => simp [pick]
  | cons u xs ih =>
    rw [pick]
    split
    · next he => simp [he]
    · next he =>
      refine ⟨Nat.succ_le_succ ih.1,?_,?_⟩
      · intro h v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact he
        · exact ih.2.1 h v hv
      · intro v hv
        exact ⟨List.mem_cons_of_mem _ (ih.2.2 v hv).1,(ih.2.2 v hv).2⟩

def remove (u : Fin n) : List (Fin n) → Table n → Table n × Nat
  | [],p => (p,0)
  | v :: vs,p =>
    let r := remove u vs (Function.update p v ((p v).erase u))
    (r.1,r.2+1)

theorem remove_count (u : Fin n) (vs : List (Fin n)) (p : Table n) :
    (remove u vs p).2 = vs.length := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih => simp [remove,ih]

theorem remove_mem (u : Fin n) (vs : List (Fin n)) (p : Table n) (x y : Fin n) :
    x ∈ (remove u vs p).1 y ↔ x ∈ p y ∧ (y ∈ vs → x ≠ u) := by
  induction vs generalizing p with
  | nil => simp [remove]
  | cons v vs ih =>
    by_cases he : y = v
    · subst v
      simp [remove,ih,and_comm]
      tauto
    · simp [remove,ih,he]

structure Result (n : Nat) where
  order : List (Fin n)
  complete : Bool
  work : Nat

def loop (g : Digraph n) : Nat → List (Fin n) → Table n → Result n
  | 0, xs, _ => ⟨[],xs.isEmpty,0⟩
  | k+1, xs, p =>
    let r := pick p xs
    match r.1 with
    | none => ⟨[],xs.isEmpty,r.2⟩
    | some u =>
      let q := remove u ((g.adj u).sort (· ≤ ·)) p
      let tail := loop g k (xs.erase u) q.1
      ⟨u :: tail.order,tail.complete,r.2 + q.2 + tail.work⟩

variable (g : Digraph n)

def Incoming (p : Table n) (xs : List (Fin n)) :=
  ∀ x y, x ∈ p y ↔ x ∈ xs ∧ g.Adj x y

theorem step {xs : List (Fin n)} {p : Table n} (hi : Incoming g p xs)
    (hn : xs.Nodup) (u : Fin n) :
    Incoming g (remove u ((g.adj u).sort (· ≤ ·)) p).1 (xs.erase u) := by
  intro x y
  rw [remove_mem,hi,Finset.mem_sort,hn.mem_erase_iff]
  by_cases hx : x = u
  · subst x; simp [Adj]
  · simp [hx]

theorem source {xs : List (Fin n)} {p : Table n} (hi : Incoming g p xs)
    (hne : xs ≠ []) (ha : g.IsDAG) : ∃ u ∈ xs, p u = ∅ := by
  let S := xs.toFinset
  have wf : WellFounded (fun a b => g.Adj a b ∧ a ∈ S ∧ b ∈ S) := by
    convert g.finite_DAG_wellFoundedOn S ha
    simp [Set.wellFoundedOn_iff]
  have ne : (S : Set (Fin n)).Nonempty := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs hne
    exact ⟨x,List.mem_toFinset.mpr hx⟩
  let u := wf.min _ ne
  have hm : u ∈ S := wf.min_mem _ ne
  refine ⟨u,List.mem_toFinset.mp hm,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  obtain ⟨h,e⟩ := (hi x u).mp hx
  have h' : x ∈ S := List.mem_toFinset.mpr h
  exact wf.not_lt_min (S : Set (Fin n)) (x := x) h' ⟨e,h',hm⟩

theorem loop_spec (k : Nat) (xs : List (Fin n)) (p : Table n)
    (hi : Incoming g p xs) (hn : xs.Nodup) (hk : xs.length ≤ k) :
    let r := loop g k xs p
    (g.IsDAG → r.complete) ∧
    (r.complete → r.order.Perm xs ∧
      ∀ u ∈ xs, ∀ v ∈ xs, g.Adj u v → r.order.idxOf u < r.order.idxOf v) := by
  induction k generalizing xs p with
  | zero => simp [loop,List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)]
  | succ k ih =>
    have hp := pick_spec p xs
    simp only [loop]
    split
    · next hnone =>
      constructor
      · intro ha
        by_cases he : xs = []
        · simp [he]
        · obtain ⟨x,hx,h0⟩ := source g hi he ha
          exact False.elim (hp.2.1 hnone _ hx h0)
      · simp
        rintro rfl
        simp
    · next u hsel =>
      obtain ⟨hu,hzero⟩ := hp.2.2 u hsel
      have hlen := List.length_erase_of_mem hu
      obtain ⟨ok,ord⟩ := ih _ _ (step g hi hn u) (hn.erase u) (by omega)
      refine ⟨ok,fun h => ?_⟩
      obtain ⟨perm,hord⟩ := ord h
      refine ⟨(List.Perm.cons u perm).trans (List.perm_cons_erase hu).symm,?_⟩
      intro a ha b hb hab
      have hbu : u ≠ b := by
        rintro rfl
        have : a ∈ p u := (hi _ _).mpr ⟨ha,hab⟩
        simp [hzero] at this
      simp only [List.idxOf_cons_ne _ hbu]
      by_cases hau : u = a
      · subst a; simp
      · rw [List.idxOf_cons_ne _ hau]
        exact Nat.succ_lt_succ (hord a (hn.mem_erase_iff.mpr ⟨Ne.symm hau,ha⟩)
          b (hn.mem_erase_iff.mpr ⟨Ne.symm hbu,hb⟩) hab)

theorem budget (k : Nat) (xs : List (Fin n)) (p : Table n) (hn : xs.Nodup) :
    (loop g k xs p).work ≤ k*n + (xs.map fun x => (g.adj x).card).sum := by
  induction k generalizing xs p with
  | zero => simp [loop]
  | succ k ih =>
    have hlen : xs.length ≤ n := by
      simpa [List.toFinset_card_of_nodup hn] using xs.toFinset.card_le_univ
    have hp := pick_spec p xs
    simp only [loop,Nat.succ_mul]
    split
    · exact (hp.1.trans hlen).trans (by omega)
    · next u hu =>
      have hm := (hp.2.2 u hu).1
      have he := ((List.perm_cons_erase hm).map (fun x => (g.adj x).card)).sum_eq
      have h := ih _ (remove u ((g.adj u).sort (· ≤ ·)) p).1 (hn.erase u)
      rw [he,remove_count,Finset.length_sort,List.map_cons,List.sum_cons]
      dsimp only
      omega

end Kahn

def topological (g : Digraph n) :=
  Kahn.loop g n (g.vertices.sort (· ≤ ·)) g.transpose.adj

theorem topological_correct (g : Digraph n) :
    ((topological g).complete ↔ g.IsDAG) ∧
    ((topological g).complete → g.IsTopologicalOrder (topological g).order) := by
  have hi : Kahn.Incoming g g.transpose.adj (g.vertices.sort (· ≤ ·)) := by
    intro x y
    simp [transpose,Adj]
  obtain ⟨done,order⟩ := Kahn.loop_spec g n _ _ hi (Finset.sort_nodup _ _) (by
    simpa using g.vertices.card_le_univ)
  have hs (h : (topological g).complete) : g.IsTopologicalOrder (topological g).order := by
    obtain ⟨hp,ho⟩ := order h
    refine ⟨hp.nodup_iff.mpr (Finset.sort_nodup _ _),fun v =>
      hp.mem_iff.trans (Finset.mem_sort _),?_⟩
    exact fun x hx y e => ho _ ((Finset.mem_sort _).mpr hx) _
      ((Finset.mem_sort _).mpr (g.adj_mem_right e)) e
  refine ⟨⟨?_,done⟩,hs⟩
  intro h v hv
  have lt {x y} (e : g.Adj x y) : (topological g).order.idxOf x < (topological g).order.idxOf y :=
    (hs h).2.2 x (g.adj_mem_left e) y e
  have strict {x y} (he : Relation.TransGen g.Adj x y) :
      (topological g).order.idxOf x < (topological g).order.idxOf y := by
    induction he with
    | single e => exact lt e
    | tail _ e ih => exact lt_trans ih (lt e)
  exact lt_irrefl _ (strict hv)

theorem topological_count (g : Digraph n) :
    (topological g).work ≤ n*n + edgeSlots g :=
  Kahn.budget _ _ _ _ (Finset.sort_nodup _ _)

end CLRS.Experiments.Traversal
