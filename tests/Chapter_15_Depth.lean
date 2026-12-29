import CLRSLean.FourthEdition.Chapter_15

namespace GreedyDepth
section
open CLRS.ActivitySelection
private def a : Activity := ⟨0,2⟩
private def b : Activity := ⟨1,2⟩
private def c : Activity := ⟨2,3⟩

-- An equal finish time allows exchanging the first activity, keeping the second.
example : ∃ tail, tail.Sublist (activitiesAfter a [b,c]) ∧ Feasible tail ∧
    (a :: tail).length = 2 := by
  have cert := CLRS.ActivitySelection.finishSorted_greedyChoiceCertificate
    (a := a) (rest := [b,c]) (selected := [c]) (by simp [a,b,c,FinishSorted])
    (by simp [activitiesAfter,a,b,c])
  obtain ⟨t, sub, feasible, h⟩ := cert.exchange [b,c] (List.sublist_cons_of_sublist a (.refl _))
    (by simp [Feasible,Before,b,c])
  have ht := sub.length_le
  have hr : (activitiesAfter a [b,c]).length = 1 := by decide
  exact ⟨t, sub, feasible, by simp only [List.length_cons, List.length_nil] at h ⊢; omega⟩
end

section
open CLRS.HuffmanV2 CLRS.HuffmanV2.HuffTree
private def table : List (Nat × Nat) := [(0,5),(1,5),(2,7)]
private def initial := (HeapHuffmanState.ofFreqs table).heap
private def first : HeapEntry := ⟨htLeaf 0 5, 3⟩
private def second : HeapEntry := ⟨htLeaf 1 5, 4⟩
private def lastEntry : HeapEntry := ⟨htLeaf 2 7, 5⟩

example : ∃ h, initial.extractMin = some (first, h) ∧ first.PriorityLE second ∧
    h.data.Perm [second,lastEntry] := by
  have he : initial.extractMin.map Prod.fst = some first := by native_decide
  cases hh : initial.extractMin with
  | none => rw [hh] at he; cases he
  | some p =>
    obtain ⟨e,h⟩ := p
    rw [hh] at he
    have hfirst : e = first := Option.some.inj he
    subst e
    have spec := CLRS.HuffmanV2.MinHeap.extractMin_spec hh
    have hp : initial.data.Perm [first,second,lastEntry] := by native_decide
    exact ⟨h, rfl, spec.2.2 second (hp.mem_iff.mpr (by simp)),
      List.Perm.cons_inv (spec.1.trans hp)⟩

example : (MinHeap.empty (HeapParams.ofFreqs [])).extractMin = none :=
  (MinHeap.extractMin_eq_none_iff _).mpr rfl

private def tree := htInner (htLeaf 2 7) (htInner (htLeaf 0 5) (htLeaf 1 5))
example : textbookCost tree = 27 ∧ textbookCost (htLeaf 0 5) = 0 ∧
    ¬consistent (htInner (htLeaf 0 5) (htLeaf 0 7)) := by
  rw [CLRS.HuffmanV2.textbookCost_eq_cost tree (by simp [tree,consistent,alphabet]),
    textbookCost_eq_cost (htLeaf 0 5) trivial]
  exact ⟨by decide, by decide, by simp [consistent,alphabet]⟩
end

section
open CLRS.Caching CLRS.OnlineCaching
private def refs : List Page := [0,1,2,0,1]
example : lruMissesGo 2 [] refs ≤ 2 * (Belady.execute 2 refs).misses + 2 ∧
    lruMissesGo 2 [] refs = 5 ∧ (Belady.execute 2 refs).misses = 4 ∧
    ¬ (0 < (0 : Nat)) :=
  ⟨CLRS.Caching.Belady.lru_le_belady (by decide) refs, by native_decide⟩

-- Evicting page 1 immediately causes a miss on the very next request.
private def original : LegalTrace {1,2} [3,1] where
  cache | 0 => {1,2} | 1 => {2,3} | _ => {1,3}
  evict | 0 => 1 | _ => 2
  init := rfl
  step := by intro t ht; change t < 2 at ht; interval_cases t <;> decide
  evict_mem := by intro t ht; change t < 2 at ht; interval_cases t <;> decide

private theorem keeps_one : 1 ∈ cacheSeq (fifoPolicy [3,1]) {1,2} [3,1] 1 := by
  have h : farthestInFuture {1,2} [3,1] 0 ≠ 1 := by
    intro bad
    have bound := farthestInFuture_max (cache := {1,2}) (σ := [3,1]) (i := 0) (p := 2) (by decide)
    rw [bad] at bound
    exact bound
  rw [cacheSeq, cacheSeq, fifo_step_fault _ _ _ _ (by decide)]
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h, by decide⟩)

example : traceMisses original = 2 ∧
    ∃ T : LegalTrace {1,2} [3,1], 1 ∈ T.cache 1 ∧ traceMisses T = 1 ∧
      traceMisses T ≤ traceMisses original := by
  have disagree : original.cache 1 ≠ cacheSeq (fifoPolicy [3,1]) {1,2} [3,1] 1 := by
    intro h
    exact (by decide : 1 ∉ original.cache 1) (h.symm ▸ keeps_one)
  obtain ⟨T, h, bound⟩ := CLRS.Caching.exchange_trace original 0 (by decide)
    (by intro s hs; have : s = 0 := Nat.eq_zero_of_le_zero hs; subst s; rfl) disagree
  have kept : 1 ∈ T.cache 1 := by rw [h 1 (by decide)]; exact keeps_one
  refine ⟨by decide, T, kept, ?_, bound⟩
  change ∑ i ∈ Finset.range 2, traceFaultAt T i = 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [traceFaultAt, T.init, kept]
end
end GreedyDepth
