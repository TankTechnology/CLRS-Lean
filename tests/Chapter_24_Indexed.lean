import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.SparseExecution.Indexed

open CLRS.Chapter26 SparseEK Indexed

#assert_axioms CLRS.Chapter26.SparseEK.Indexed.build_reverse
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.lookup_push
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.augment_flow
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.augment_writes
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.executeIndexed_value
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.executeIndexed_cut
#assert_axioms CLRS.Chapter26.SparseEK.Indexed.executeIndexed_writes

private def net : FlowNetwork Bool where
  s := false
  t := true
  c u v := if u = v then 0 else if u then 7 else 2
  hc_nonneg u v := by split_ifs <;> norm_num
  hc_self := by simp
  hs_ne_t := by decide

private noncomputable def rows := fromRows net

-- Sending two units forward leaves nine available in reverse. Sending
-- one back restores one unit of forward capacity.
example :
    let r := push rows (initial rows) (false,true) 2
    let t := push rows r (true,false) 1
    lookup rows r (true,false) = 9 ∧ lookup rows t (false,true) = 1 ∧
      lookup rows t (true,false) = 8 := by
  have a : (false,true) ∈ support net := by simp [net]
  have b : (true,false) ∈ support net := by simp [net]
  dsimp only
  simp only [lookup_push rows _ _ _ b, lookup_push rows _ _ _ a, lookup_initial]
  norm_num [net, Flow.edgeDelta]

example :
    let r := executeIndexed rows (sparsePolicy rows)
    (r.flow rows).value = (executeEarly rows).flow.value ∧ (r.flow rows).value = 2 := by
  refine ⟨executeIndexed_value _ _ _, ?_⟩
  obtain ⟨hs,ht,hv⟩ := executeIndexed_cut rows (sparsePolicy rows)
  have hc : cut rows (sparsePolicy rows) = {false} := by
    ext b
    cases b
    · exact iff_of_true hs (by simp)
    · exact iff_of_false ht (by simp)
  rw [hc, show ({false} : Finset Bool)ᶜ = {true} by decide] at hv
  simpa [net] using hv

private def emptyNet : FlowNetwork Bool where
  s := false
  t := true
  c _ _ := 0
  hc_nonneg _ _ := le_rfl
  hc_self _ := rfl
  hs_ne_t := by decide

example :
    let i := fromRows emptyNet
    probes emptyNet = 4 ∧ (keys i).length = 0 ∧ (executeIndexed i (sparsePolicy i)).writes = 0 := by
  have he : support emptyNet = ∅ := by ext ⟨x,y⟩; simp [emptyNet]
  intro i
  have h := executeIndexed_writes i (sparsePolicy i)
  simp [record_count, he, probes_eq] at h ⊢
  exact h
