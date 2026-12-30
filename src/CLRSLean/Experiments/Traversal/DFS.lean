import CLRSLean.Experiments.Traversal.BFS

/-!
# Executable depth-first forests

An activation removes a white vertex, searches its sorted adjacency list
before resuming the suspended root list, then records a finish time. The
remaining potential pays for the still unexamined adjacency lists and for
both stack events of every undiscovered vertex. Fuel bounds control calls.
-/

namespace CLRS.Experiments.Traversal

open CLRS.Chapter22.Graph
variable {n : Nat}

namespace Depth

structure Node (n : Nat) where
  vertex : Fin n
  parent : Option (Fin n)
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

structure Forest (n : Nat) where
  remaining : Finset (Fin n)
  visits : List (Node n)
  clock : Nat
  work : Nat

def potential (g : Digraph n) (white : Finset (Fin n)) :=
  ∑ v ∈ white, ((g.adj v).card + 2)

def loop (g : Digraph n) :
    Nat → List (Fin n) → Finset (Fin n) → Option (Fin n) → Nat → Forest n
  | 0, _, w, _, t => ⟨w,[],t,0⟩
  | _+1, [], w, _, t => ⟨w,[],t,0⟩
  | k+1, u :: us, w, p, t =>
    if u ∈ w then
      let sub := loop g k ((g.adj u).sort (· ≤ ·)) (w.erase u) (some u) (t+1)
      let rest := loop g k us sub.remaining p (sub.clock+1)
      ⟨rest.remaining, ⟨u,p,t,sub.clock⟩ :: (sub.visits ++ rest.visits), rest.clock,
       3 + sub.work + rest.work⟩
    else
      let rest := loop g k us w p t
      { rest with work := 1 + rest.work }

def Encloses (a b : Node n) := a.start < b.start ∧ b.stop < a.stop

structure Sound (g : Digraph n) (xs : List (Fin n)) (w : Finset (Fin n)) (p : Option (Fin n))
    (t : Nat) (f : Forest n) : Prop where
  subset : f.remaining ⊆ w
  processed : ∀ u ∈ xs, u ∉ f.remaining
  visited : ∀ u, u ∈ f.visits.map Node.vertex ↔ u ∈ w ∧ u ∉ f.remaining
  once : (f.visits.map Node.vertex).Nodup
  clock : t ≤ f.clock
  times : ∀ a ∈ f.visits, t ≤ a.start ∧ a.start < a.stop ∧ a.stop < f.clock
  parents : ∀ a ∈ f.visits, ∀ v, a.parent = some v → g.Adj v a.vertex ∧
    (p = some v ∨ ∃ b ∈ f.visits, b.vertex = v ∧ Encloses b a)
  balance : f.work + potential g f.remaining = xs.length + potential g w

theorem empty (g : Digraph n) (w : Finset (Fin n)) (p : Option (Fin n)) (t : Nat) :
    Sound g [] w p t ⟨w,[],t,0⟩ := by
  constructor <;> simp

theorem skip (g : Digraph n) (u : Fin n) (us : List (Fin n)) (w : Finset (Fin n))
    (p : Option (Fin n)) (t : Nat) (h : u ∉ w) (r : Forest n) (hr : Sound g us w p t r) :
    Sound g (u::us) w p t {r with work := 1 + r.work} := by
  refine ⟨hr.subset,?_,hr.visited,hr.once,hr.clock,hr.times,hr.parents,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact fun hm => h (hr.subset hm)
    · exact hr.processed x hx
  · simp only [List.length_cons]
    have := hr.balance
    omega

theorem descend (g : Digraph n) (u : Fin n) (us : List (Fin n)) (w : Finset (Fin n))
    (p : Option (Fin n)) (t : Nat) (h : u ∈ w) (he : ∀ v, p = some v → g.Adj v u)
    (sub rest : Forest n)
    (hs : Sound g ((g.adj u).sort (· ≤ ·)) (w.erase u) (some u) (t+1) sub)
    (hr : Sound g us sub.remaining p (sub.clock+1) rest) :
    Sound g (u::us) w p t
      ⟨rest.remaining, ⟨u,p,t,sub.clock⟩ :: (sub.visits ++ rest.visits),
       rest.clock,3 + sub.work + rest.work⟩ := by
  have hsw : sub.remaining ⊆ w.erase u := hs.subset
  have hrs : rest.remaining ⊆ sub.remaining := hr.subset
  have hnu : u ∉ sub.remaining := fun hx => Finset.notMem_erase _ _ (hsw hx)
  have hnr : u ∉ rest.remaining := fun hx => hnu (hrs hx)
  have hsc := hs.clock
  have hrc := hr.clock
  constructor
  · exact hrs.trans (hsw.trans (Finset.erase_subset u w))
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hnr
    · exact hr.processed x hx
  · intro x
    simp only [List.map_cons,List.map_append,List.mem_cons,List.mem_append,hs.visited,
      hr.visited,Finset.mem_erase]
    by_cases hx : x = u
    · subst x; simp [h,hnr]
    · have := fun a : x ∈ sub.remaining => (Finset.mem_erase.mp (hsw a)).2
      have := fun a : x ∈ rest.remaining => hrs a
      tauto
  · simp only [List.map_cons,List.map_append,List.nodup_cons,List.mem_append,hs.visited,
      hr.visited,Finset.mem_erase]
    refine ⟨by simp [hnu],hs.once.append hr.once (List.disjoint_left.mpr ?_)⟩
    intro v hv hv'
    exact ((hs.visited _).mp hv).2 ((hr.visited _).mp hv').1
  · dsimp; omega
  · intro a ha
    simp only [List.mem_cons,List.mem_append] at ha
    rcases ha with rfl|ha|ha
    · dsimp; omega
    · have := hs.times a ha
      dsimp; omega
    · have := hr.times a ha
      dsimp; omega
  · intro a ha v hv
    simp only [List.mem_cons,List.mem_append] at ha
    rcases ha with rfl|ha|ha
    · exact ⟨he v hv,Or.inl hv⟩
    · obtain ⟨hadj,hpar⟩ := hs.parents a ha _ hv
      refine ⟨hadj,Or.inr ?_⟩
      rcases hpar with hpar|⟨b,hb,bv,bt⟩
      · have ht := hs.times a ha
        exact ⟨_,List.mem_cons_self,Option.some.inj hpar,by unfold Encloses; dsimp; omega⟩
      · exact ⟨b,by simp [hb],bv,bt⟩
    · obtain ⟨hadj,hpar⟩ := hr.parents a ha _ hv
      refine ⟨hadj,hpar.imp_right ?_⟩
      rintro ⟨b,hb,bv,bt⟩
      exact ⟨b,by simp [hb],bv,bt⟩
  · have hs' := hs.balance
    have hr' := hr.balance
    have heq : potential g (w.erase u) + ((g.adj u).card + 2) = potential g w :=
      Finset.sum_erase_add _ _ h
    rw [Finset.length_sort] at hs'
    simp only [List.length_cons]
    omega

theorem loop_sound (g : Digraph n) (k : Nat) (xs : List (Fin n)) (w : Finset (Fin n))
    (p : Option (Fin n)) (t : Nat) (hk : xs.length + potential g w ≤ k)
    (he : ∀ u ∈ xs, ∀ v, p = some v → g.Adj v u) :
    Sound g xs w p t (loop g k xs w p t) := by
  induction k generalizing xs w p t with
  | zero =>
    have hz : xs.length = 0 := by omega
    rw [List.eq_nil_of_length_eq_zero hz]
    exact empty g w p t
  | succ k ih =>
    cases xs with
    | nil => exact empty g w p t
    | cons u us =>
      rw [List.length_cons] at hk
      rw [loop]
      split
      · next h =>
        have heq : potential g (w.erase u) + ((g.adj u).card + 2) = potential g w :=
          Finset.sum_erase_add _ _ h
        have hs := ih ((g.adj u).sort (· ≤ ·)) (w.erase u) (some u) (t+1)
          (by rw [Finset.length_sort]; omega)
          (by intro x hx v hv; cases hv; exact (Finset.mem_sort _).mp hx)
        have hsub := hs.subset.trans (Finset.erase_subset u w)
        have hle : potential g _ ≤ potential g w := Finset.sum_le_sum_of_subset hsub
        exact descend g u us w p t h (he u List.mem_cons_self) _ _ hs
          (ih _ _ _ _ (by omega) (fun x hx => he x (List.mem_cons_of_mem _ hx)))
      · next h =>
        exact skip g u us w p t h _ (ih _ _ _ _ (by omega)
          (fun x hx => he x (List.mem_cons_of_mem _ hx)))

end Depth

open Depth

def dfs (g : Digraph n) : Forest n :=
  loop g (3*g.vertices.card + edgeSlots g) (g.vertices.sort (· ≤ ·)) g.vertices none 0

theorem dfs_spec (g : Digraph n) :
    Sound g (g.vertices.sort (· ≤ ·)) g.vertices none 0 (dfs g) := by
  apply loop_sound
  · simp [potential,edgeSlots_eq,edgeCount,Finset.sum_add_distrib]
    omega
  · simp

theorem dfs_correct (g : Digraph n) :
    let f := dfs g
    (f.visits.map Node.vertex).Nodup ∧
    (∀ v, v ∈ f.visits.map Node.vertex ↔ v ∈ g.vertices) ∧
    (∀ a ∈ f.visits, a.start < a.stop ∧ a.stop < f.clock) ∧
    ∀ a ∈ f.visits, ∀ v, a.parent = some v → g.Adj v a.vertex ∧
      ∃ b ∈ f.visits, b.vertex = v ∧ Encloses b a := by
  have h := dfs_spec g
  refine ⟨h.once,?_,fun a ha => (h.times a ha).2,?_⟩
  · intro v
    rw [h.visited]
    exact ⟨And.left,fun hv => ⟨hv,h.processed _ ((Finset.mem_sort _).mpr hv)⟩⟩
  · intro a ha v hv
    simpa using h.parents a ha v hv

theorem dfs_count (g : Digraph n) : (dfs g).work = 3*g.vertices.card + edgeSlots g := by
  have h := dfs_spec g
  have he : (dfs g).remaining = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun v hv => h.processed v ((Finset.mem_sort _).mpr (h.subset hv)) hv
  have hb := h.balance
  simp [he,potential,Finset.sum_add_distrib] at hb
  rw [edgeSlots_eq,edgeCount]
  omega

end CLRS.Experiments.Traversal
