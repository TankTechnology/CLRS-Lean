import CLRSLean.Experiments.Graph.Base
import CLRSLean.FourthEdition.Chapter_20

/-!
# FIFO search with deterministic adjacency lists

Chapter 20 iterates through a finite set in an unspecified order. Here the
queue appends the unvisited neighbors in increasing vertex order. Each such
block has one level, so the book's invariant survives this permutation.
-/

namespace CLRS.Experiments.Traversal

open CLRS.Chapter22.Graph
open CLRS.Experiments.Graph
variable {n : Nat}

abbrev Digraph (n : Nat) := CLRS.Chapter22.Graph (Fin n)

/-- Convert the shared integer network once. Weights are ignored by the
unweighted algorithms. -/
def unweighted (g : Network (Fin n)) : Digraph n where
  vertices := Finset.univ
  adj := (Vector.ofFn fun u : Fin n => ((g.edges.filter (·.1 == u)).map Prod.snd).toFinset).get
  adj_sub := by simp
  adj_outside := by simp

@[simp] theorem adjacency (g : Network (Fin n)) (u v : Fin n) :
    (unweighted g).Adj u v ↔ (u,v) ∈ g.edges := by
  simp [Adj, unweighted]

def edgeSlots (g : Digraph n) := (g.vertices.sort (· ≤ ·) |>.map fun v => (g.adj v).card).sum

theorem edgeSlots_eq (g : Digraph n) : edgeSlots g = g.edgeCount := by
  unfold edgeSlots edgeCount
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

namespace FIFO

abbrev State (n : Nat) := BFSState (Fin n)

def start (s : Fin n) : State n :=
  ⟨{s},[s], fun v => if v = s then some 0 else none, fun _ => none⟩

def step (g : Digraph n) (st : State n) (u : Fin n) (rest : List (Fin n)) : State n :=
  let fresh := (g.adj u).filter fun v => v ∉ st.visited
  ⟨st.visited ∪ fresh, rest ++ fresh.sort (· ≤ ·),
   fun v => if v ∈ fresh then some (st.level u + 1) else st.distance v,
   fun v => if v ∈ fresh then some u else st.parent v⟩

variable (g : Digraph n) (st : State n) (u : Fin n) (rest : List (Fin n))

theorem perm : (step g st u rest).queue.Perm (g.bfsStateAdvance st u rest).queue :=
  ((g.bfsNewNeighbors st u).sort_perm_toList (· ≤ ·)).append_left rest

theorem inv_step (s : Fin n) (hq : st.queue = u :: rest) (hi : g.BFSDistanceInvariant s st) :
    g.BFSDistanceInvariant s (step g st u rest) := by
  have old := g.bfsDistanceInvariant_step hq hi
  let ref := g.bfsStateAdvance st u rest
  let block := g.bfsNewNeighbors st u
  have ordered : (rest ++ block.toList).Pairwise (fun a b => ref.level a ≤ ref.level b) :=
    old.queue_ordered
  obtain ⟨hr,_,hc⟩ := List.pairwise_append.mp ordered
  have level {v : Fin n} (h : v ∈ block) : ref.level v = st.level u + 1 :=
    g.bfsStateAdvance_level_of_new h
  have hp {v : Fin n} : v ∈ (step g st u rest).queue ↔ v ∈ ref.queue := (perm g st u rest).mem_iff
  refine ⟨fun x h hx => old.closed x h (mt hp.mpr hx), fun x h => old.queued x (hp.mp h),
    old.source_distance, old.source_parent, old.distance_iff_visited, old.distance_zero,
    old.parent_exists, old.parent_unvisited, old.parent_step, ?_, ?_,
    fun x h hx => old.processed_edge x h (mt hp.mpr hx)⟩
  · change (rest ++ block.sort (· ≤ ·)).Pairwise (fun a b => ref.level a ≤ ref.level b)
    refine List.pairwise_append.mpr ⟨hr,?_,fun a ha b hb => hc a ha b
      (Finset.mem_toList.mpr ((Finset.mem_sort _).mp hb))⟩
    apply List.pairwise_of_reflexive_of_forall_ne
    intro a ha b hb _
    rw [level ((Finset.mem_sort _).mp ha), level ((Finset.mem_sort _).mp hb)]
  · intro x xs hx v hv
    change rest ++ block.sort (· ≤ ·) = x :: xs at hx
    change ref.level v ≤ ref.level x + 1
    cases rest with
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at hx
      rw [← hx.1]
      exact old.visited_span y _ rfl v hv
    | nil =>
      have hx' : x ∈ block := (Finset.mem_sort (· ≤ ·)).mp (by simpa using
        (show x ∈ [] ++ block.sort (· ≤ ·) by rw [hx]; simp))
      have hm : x ∈ block.toList := Finset.mem_toList.mpr hx'
      cases ht : block.toList with
      | nil => simp [ht] at hm
      | cons y ys =>
        have hy : y ∈ block := Finset.mem_toList.mp (by rw [ht]; simp)
        have hv' : ref.level v ≤ ref.level y + 1 :=
          old.visited_span y ys (by exact ht) v hv
        rw [level hx', ← level hy]
        exact hv'

structure Result (n : Nat) where
  state : State n
  order : List (Fin n)
  work : Nat
  enqueued : Nat

def loop (g : Digraph n) : Nat → State n → Result n
  | 0, t => ⟨t,[],0,0⟩
  | k+1, t =>
    match t.queue with
    | [] => ⟨t,[],0,0⟩
    | x :: xs =>
      let r := loop g k (step g t x xs)
      ⟨r.state, x :: r.order, 1 + (g.adj x).card + r.work,
        ((g.adj x).filter fun v => v ∉ t.visited).card + r.enqueued⟩

theorem loop_inv (s : Fin n) (k : Nat) (t : State n)
    (hi : g.BFSDistanceInvariant s t) (hn : t.queue.Nodup)
    (hk : g.bfsMeasure t.visited t.queue ≤ k) :
    let r := loop g k t
    g.BFSDistanceInvariant s r.state ∧ r.state.queue = [] ∧
      r.work + g.bfsWork t.visited t.queue = g.bfsWork r.state.visited r.state.queue := by
  induction k generalizing t with
  | zero =>
    have he : t.queue = [] := by simpa [bfsMeasure] using (show t.queue.length ≤ 0 from
      (Nat.le_add_right _ _).trans hk)
    exact ⟨hi,he,Nat.zero_add _⟩
  | succ k ih =>
    cases hq : t.queue with
    | nil => simp [loop,hq,hi]
    | cons x xs =>
      have inv := inv_step g t x xs s hq hi
      have hp := perm g t x xs
      have hprev := hi.queued
      rw [hq] at hn hk hprev
      have nd := hp.nodup_iff.mpr (g.bfsStateAdvance_queue_nodup hn hprev)
      have hm : g.bfsMeasure (step g t x xs).visited (step g t x xs).queue ≤ k := by
        have he := g.bfsMeasure_decreasing (u := x) (rest := xs) (visited := t.visited)
        unfold bfsMeasure at *
        rw [hp.length_eq]
        change (g.bfsStateAdvance t x xs).queue.length +
          (g.vertices \ (g.bfsStateAdvance t x xs).visited).card ≤ k
        rw [show (g.bfsStateAdvance t x xs).queue.length +
          (g.vertices \ (g.bfsStateAdvance t x xs).visited).card = _ from he]
        omega
      obtain ⟨ha,hb,hc⟩ := ih _ inv nd hm
      have he : (step g t x xs).queue.toFinset = (g.bfsStateAdvance t x xs).queue.toFinset := by
        ext v; simp only [List.mem_toFinset,hp.mem_iff]
      have stepwork : g.bfsWork (step g t x xs).visited (step g t x xs).queue =
          g.bfsWork t.visited (x :: xs) + 1 + (g.adj x).card := by
        unfold bfsWork
        rw [he]
        exact g.bfsWork_step (hprev x (by simp)) (List.nodup_cons.mp hn).1
      rw [stepwork] at hc
      simp only [loop,hq]
      exact ⟨ha,hb,by omega⟩

/-- Each new neighbor enters both the queue and the visited set. -/
theorem balance (k : Nat) (t : State n) :
    let r := loop g k t
    t.queue.length + r.enqueued = r.order.length + r.state.queue.length ∧
    t.visited.card + r.enqueued = r.state.visited.card := by
  induction k generalizing t with
  | zero => simp [loop]
  | succ k ih =>
    cases hq : t.queue with
    | nil => simp [loop,hq]
    | cons u us =>
      obtain ⟨hq',hv⟩ := ih (step g t u us)
      have dis : Disjoint t.visited (g.bfsNewNeighbors t u) := by
        simp [Finset.disjoint_left,bfsNewNeighbors]; aesop
      have hc : (step g t u us).visited.card =
          t.visited.card + (g.bfsNewNeighbors t u).card := Finset.card_union_of_disjoint dis
      have he : (step g t u us).queue.length = us.length + (g.bfsNewNeighbors t u).card := by
        simp [step,bfsNewNeighbors]
      rw [hc] at hv
      rw [he] at hq'
      simp only [loop,hq,List.length_cons]
      unfold bfsNewNeighbors at hq' hv
      constructor <;> omega

end FIFO

open FIFO

def bfs (g : Digraph n) (s : Fin n) := loop g g.vertices.card (start s)

theorem bfs_spec (g : Digraph n) (s : Fin n) (hs : s ∈ g.vertices) :
    let r := bfs g s
    g.BFSDistanceInvariant s r.state ∧ r.state.queue = [] ∧
      r.work = g.bfsWork r.state.visited r.state.queue := by
  have hm : g.bfsMeasure (start s).visited (start s).queue ≤ g.vertices.card := by
    simp [bfsMeasure,start,Finset.sdiff_singleton_eq_erase,Finset.card_erase_of_mem hs]
    have : 1 ≤ g.vertices.card := Finset.one_le_card.mpr ⟨s,hs⟩
    omega
  have aux := loop_inv g s _ (start s) (g.bfsDistanceInvariant_init) (by simp [start]) hm
  simpa [bfs,start,bfsWork] using aux

/-- Including the source, each enqueue has exactly one corresponding
dequeue. This provides a separate bound for counting both queue operations. -/
theorem bfs_queue (g : Digraph n) (s : Fin n) (hs : s ∈ g.vertices) :
    let r := bfs g s
    1 + r.enqueued = r.order.length ∧ r.order.length = r.state.visited.card ∧
    1 + r.enqueued + r.order.length ≤ 2*n := by
  have hq := (bfs_spec g s hs).2.1
  obtain ⟨ha,hb⟩ := balance g g.vertices.card (start s)
  change 1 + (bfs g s).enqueued = (bfs g s).order.length + (bfs g s).state.queue.length at ha
  rw [hq] at ha
  have hc : 1 + (bfs g s).enqueued = (bfs g s).state.visited.card := by
    simpa only [start,Finset.card_singleton,bfs] using hb
  have hd : (bfs g s).state.visited.card ≤ n := by
    simpa using (bfs g s).state.visited.card_le_univ
  simp only [List.length_nil,Nat.add_zero] at ha
  dsimp only
  exact ⟨ha,ha.symm.trans hc,by omega⟩

theorem bfs_correct (g : Digraph n) (s : Fin n) (hs : s ∈ g.vertices) (v : Fin n) :
    let r := (bfs g s).state
    (v ∈ r.visited ↔ g.Reachable s v) ∧
      (∀ d, r.distance v = some d ↔ g.IsShortestDistance s v d) ∧
      (∀ d, r.distance v = some d → BFSParentPath r.parent s v d) := by
  let r := (bfs g s).state
  obtain ⟨hi,hq,_⟩ := bfs_spec g s hs
  have attain {d} (h : r.distance v = some d) : g.ReachableIn s v d :=
    hi.parentPath_reachableIn g (hi.parentPath_of_distance g h)
  have optimal {w k} (hp : g.ReachableIn s w k) : ∃ d, r.distance w = some d ∧ d ≤ k := by
    induction hp with
    | refl => exact ⟨0,hi.source_distance,le_rfl⟩
    | @tail u w k _ e ih =>
      obtain ⟨du,hu,hle⟩ := ih
      have hv := (hi.distance_iff_visited u).mpr ⟨du,hu⟩
      have hnu : u ∉ r.queue := by simp [r,hq]
      obtain ⟨dw,hw⟩ := (hi.distance_iff_visited w).mp (hi.closed u hv hnu w e)
      have hx := hi.processed_edge u hv hnu w e
      change r.distance w = some dw at hw
      change r.level w ≤ r.level u + 1 at hx
      simp only [BFSState.level,hu,hw,Option.getD_some] at hx
      exact ⟨dw,hw,by omega⟩
  refine ⟨⟨?_,?_⟩,fun d => ⟨fun hd => ⟨attain hd,?_⟩,?_⟩,fun _ h => hi.parentPath_of_distance g h⟩
  · intro hv
    obtain ⟨d,hd⟩ := (hi.distance_iff_visited v).mp hv
    exact (attain hd).reachable g
  · intro hv
    obtain ⟨_,hp⟩ := (g.reachable_iff_exists_reachableIn).mp hv
    obtain ⟨d,hd,_⟩ := optimal hp
    exact (hi.distance_iff_visited v).mpr ⟨d,hd⟩
  · intro k hk
    obtain ⟨a,ha,h⟩ := optimal hk
    exact Option.some.inj (hd.symm.trans ha) ▸ h
  · intro h
    obtain ⟨a,ha,hle⟩ := optimal h.1
    rw [le_antisymm hle (h.2 a (attain ha))] at ha
    exact ha

theorem bfs_count (g : Digraph n) (s : Fin n) (hs : s ∈ g.vertices) :
    (bfs g s).work ≤ n + edgeSlots g := by
  obtain ⟨hi,hq,hw⟩ := bfs_spec g s hs
  have hsub : (bfs g s).state.visited ⊆ g.vertices :=
    fun v h => g.reachable_mem_vertices hs ((bfs_correct g s hs v).1.mp h)
  rw [hw,hq,edgeSlots_eq]
  simp [bfsWork,edgeCount]
  exact Nat.add_le_add (by simpa using (bfs g s).state.visited.card_le_univ)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _))

end CLRS.Experiments.Traversal
