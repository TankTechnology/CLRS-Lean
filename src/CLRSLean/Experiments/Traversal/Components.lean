import CLRSLean.Experiments.Traversal.BFS

/-!
# Strongly connected components by mutual reachability

For each root, intersect the forward and reverse BFS sets. The resulting
partition has the same specification as Kosaraju. This variant spends more
work in exchange for a direct witness for each vertex pair.
-/

namespace CLRS.Experiments.Traversal
open CLRS.Chapter22.Graph
variable {n : Nat}

structure Components (n : Nat) where
  blocks : List (Finset (Fin n))
  work : Nat

def pairedSearch (g : Digraph n) (u : Fin n) : Finset (Fin n) × Nat :=
  let f := bfs g u
  let b := bfs g.transpose u
  (f.state.visited ∩ b.state.visited, f.work + b.work)

theorem mutual_spec (g : Digraph n) {u : Fin n} (hu : u ∈ g.vertices) :
    (↑(pairedSearch g u).1 : Set (Fin n)) = g.sccOf u := by
  ext v
  simp only [pairedSearch, Finset.mem_coe,Finset.mem_inter,(bfs_correct g u hu v).1,
    (bfs_correct g.transpose u hu v).1, transpose_reachable]
  rfl

def scc (g : Digraph n) : Components n :=
  let pairs := (g.vertices.sort (· ≤ ·)).map (pairedSearch g)
  ⟨(pairs.map Prod.fst).dedup, (pairs.map Prod.snd).sum⟩

theorem scc_correct (g : Digraph n) :
    (scc g).blocks.Nodup ∧ g.IsSCCPartition (scc g).blocks := by
  have ok (C : Finset (Fin n)) (h : C ∈ (scc g).blocks) : g.IsSCC C := by
    simp [scc] at h
    obtain ⟨u,hu,rfl⟩ := h
    rw [mutual_spec g hu]
    exact g.isSCC_sccOf hu
  refine ⟨List.nodup_dedup _,fun C h => (ok C h).subset_vertices g,?_,?_,?_,?_⟩
  · intro C h
    obtain ⟨v,hv⟩ := (ok C h).nonempty g
    exact ⟨v,hv⟩
  · intro C h
    exact (ok C h).stronglyConnected g
  · intro C h w hw hs
    obtain ⟨hw,hno⟩ := Finset.mem_sdiff.mp hw
    exact hno ((ok C h).maximal g w hw hs)
  · intro v hv
    have hm : (pairedSearch g v).1 ∈ (scc g).blocks := by
      simp [scc]
      exact ⟨v,hv,rfl⟩
    have hself : v ∈ (pairedSearch g v).1 := by
      change v ∈ (↑(pairedSearch g v).1 : Set (Fin n))
      rw [mutual_spec _ hv]
      exact g.stronglyConnected_refl v
    refine ⟨_,⟨hm,hself⟩,?_⟩
    rintro C ⟨h,hv'⟩
    exact Finset.coe_injective (g.IsSCC_eq_of_nonempty_inter (ok C h) (ok _ hm) ⟨v,hv',hself⟩)

theorem scc_count (g : Digraph n) : (scc g).work ≤ n * (2 * (n + edgeSlots g)) := by
  let pairs := (g.vertices.sort (· ≤ ·)).map (pairedSearch g)
  have len : (pairs.map Prod.snd).length ≤ n := by simpa [pairs] using g.vertices.card_le_univ
  have bound : ∀ x ∈ pairs.map Prod.snd, x ≤ 2 * (n + edgeSlots g) := by
    simp only [pairs,List.mem_map,Finset.mem_sort]
    rintro x ⟨p,⟨v,hv,rfl⟩,rfl⟩
    have ht := bfs_count g.transpose v hv
    rw [edgeSlots_eq,edgeCount_transpose,← edgeSlots_eq] at ht
    exact (Nat.add_le_add (bfs_count g v hv) ht).trans_eq (two_mul _).symm
  exact (List.sum_le_card_nsmul _ _ bound).trans (by
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ len)

end CLRS.Experiments.Traversal
