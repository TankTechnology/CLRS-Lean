import CLRSLean.Experiments.Flow.Network

/-!
# Dense level search for Edmonds–Karp

At depth d the table contains exactly the vertices reachable in at most d
arcs. A new entry extends the route of the least eligible predecessor.
The cost counts residual tests in the dense predecessor scans that build
the reached sets. Route reconstruction and the finite-set operations are
outside this count.
-/

namespace CLRS.Experiments.EK

open CLRS.Chapter26 Finset

variable {V : Type} [Fintype V] [LinearOrder V] {g : Network V} (a : State g)

structure Layer (d : ℕ) where
  seen : Finset V
  route : V → List V
  source : g.s ∈ seen
  reaches : ∀ v ∈ seen,
    (route v).head? = some g.s ∧ (route v).getLast? = some v ∧
    (route v).IsChain a.flow.residualEdge ∧ (route v).Nodup ∧
    (∀ w ∈ route v, w ∈ seen) ∧
    (route v).length ≤ d + 1 ∧ ResidualPathLength a.flow g.s v ((route v).length - 1)
  covers : ∀ v k, ResidualPathLength a.flow g.s v k → k ≤ d → v ∈ seen

def start : Layer a 0 where
  seen := {g.s}
  route _ := [g.s]
  source := mem_singleton_self _
  reaches := by
    intro v hv
    obtain rfl := mem_singleton.mp hv
    simp [ResidualPathLength.refl]
  covers := by
    intro v k path h
    obtain rfl := Nat.eq_zero_of_le_zero h
    cases path
    exact mem_singleton_self _

variable {a} {d : ℕ} (b : Layer a d)

/-- Compute all predecessors in the current reached set on residual arcs. -/
def Layer.parents (v : V) := b.seen.filter (fun u => 0 < available a u v)

def Layer.next := b.seen ∪ univ.filter fun v => (b.parents v).Nonempty

theorem Layer.sub : b.seen ⊆ b.next := subset_union_left

theorem Layer.mem_parent {u v : V} :
    u ∈ b.parents v ↔ u ∈ b.seen ∧ a.flow.residualEdge u v := by
  simp [parents, edge_iff]

def Layer.extend (v : V) :=
  if he : (b.parents v).Nonempty then b.route ((b.parents v).min' he) ++ [v]
  else []

def Layer.advance : Layer a (d + 1) where
  seen := b.next
  route v := if v ∈ b.seen then b.route v else b.extend v
  source := b.sub b.source
  reaches := by
    intro v hv
    split_ifs with old
    · obtain ⟨x,y,z,w,t,m,n⟩ := b.reaches v old
      exact ⟨x,y,z,w,fun r hr => b.sub (t r hr), by omega,n⟩
    · have hp := (mem_filter.mp ((mem_union.mp hv).resolve_left old)).2
      let u := (b.parents v).min' hp
      obtain ⟨hu,edge⟩ := b.mem_parent.mp (min'_mem _ hp)
      obtain ⟨x,y,z,w,t,m,n⟩ := b.reaches u hu
      rw [extend, dif_pos hp]
      have hn : (b.route u).length ≠ 0 := by
        intro h
        rw [List.length_eq_zero_iff.mp h] at x
        contradiction
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · simp [List.head?_append, x, u]
      · simp
      · refine IsChain_append_last z ?_
        intro i hi
        rw [y] at hi
        obtain rfl := Option.mem_some_iff.mp hi
        exact edge
      · exact w.append (by simp) (List.disjoint_singleton.mpr (fun h => old (t v h)))
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact b.sub (t i hi)
        · exact (List.mem_singleton.mp hi).symm ▸ hv
      · simpa only [List.length_append, List.length_singleton] using Nat.succ_le_succ m
      · rw [List.length_append, List.length_singleton,
          show (b.route u).length + 1 - 1 = (b.route u).length - 1 + 1 by omega]
        exact .tail _ _ _ _ n edge
  covers := by
    intro v k path h
    cases path with
    | refl => exact b.sub b.source
    | tail u v k prev edge =>
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,u,
        b.mem_parent.mpr ⟨b.covers _ _ prev (by omega),edge⟩⟩))

theorem Layer.closed (ht : g.t ∉ b.seen) (stable : b.next = b.seen) :
    Closed g a.f b.seen := by
  refine ⟨b.source,ht,?_⟩
  intro u hu v hv
  have hn : ¬0 < available a u v := by
    intro h
    have hm : v ∈ b.next := mem_union.mpr (.inr (mem_filter.mpr
      ⟨mem_univ _,u,mem_filter.mpr ⟨hu,h⟩⟩))
    exact hv (stable ▸ hm)
  have := a.valid.1 u v
  unfold available at hn
  omega

/-- An executable representation with the chapter's full shortest-path proof. -/
structure Path (a : State g) where
  vertices : List V
  spec : ∃ p : ShortestAugmentingPath a.flow, p.path.vertices = vertices

noncomputable def Path.shortest (p : Path a) := p.spec.choose

theorem Path.correct (p : Path a) : p.shortest.path.vertices = p.vertices :=
  p.spec.choose_spec

def Layer.found (ht : g.t ∈ b.next) (old : g.t ∉ b.seen) : Path a where
  vertices := b.advance.route g.t
  spec := by
    obtain ⟨x,y,z,w,_,m,n⟩ := b.advance.reaches g.t ht
    let q : a.flow.AugmentingPath := ⟨_,z,x,y,w⟩
    have dist : IsShortestDist a.flow g.s g.t q.edges.length := by
      rw [Flow.ResidualPath.edges_length]
      refine ⟨n,?_⟩
      intro k h
      have : ¬ k ≤ d := fun hkd => old (b.covers _ k h hkd)
      change (b.advance.route g.t).length - 1 ≤ k
      omega
    exact ⟨⟨q,dist⟩,rfl⟩

inductive Outcome (a : State g) where
  | found (path : Path a)
  | done (cut : Finset V) (closed : Closed g a.f cut)

structure Search (a : State g) (fuel : ℕ) where
  out : Outcome a
  probes : ℕ
  bound : probes ≤ fuel * (Fintype.card V ^ 2)

/-- One breadth-first layer consumes at most one full square of probes.
Strict growth bounds the number of layers independently of capacities. -/
def bfs : (fuel : ℕ) → {d : ℕ} → (b : Layer a d) → g.t ∉ b.seen →
    Fintype.card V < b.seen.card + fuel → Search a fuel
  | 0, _, b, _, h => by have := card_le_univ b.seen; omega
  | k+1, _, b, ht, h => by
    let work := b.seen.card * Fintype.card V
    have hw : work ≤ Fintype.card V ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (card_le_univ b.seen)
    have hs : work ≤ (k+1) * Fintype.card V ^ 2 :=
      hw.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    if ok : g.t ∈ b.next then
      exact ⟨.found (b.found ok ht),work,hs⟩
    else if stable : b.next = b.seen then
      exact ⟨.done b.seen (b.closed ht stable),work,hs⟩
    else
      have hg := card_lt_card (show b.seen ⊂ b.next from b.sub.ssubset_of_ne (Ne.symm stable))
      let tail := bfs k b.advance ok (by change Fintype.card V < b.next.card + k; omega)
      exact ⟨tail.out,tail.probes + work, by rw [Nat.succ_mul]; exact Nat.add_le_add tail.bound hw⟩

def search (a : State g) : Search a (Fintype.card V) :=
  bfs _ (start a) (by simpa [start] using g.distinct.symm) (by simp [start])

end CLRS.Experiments.EK
