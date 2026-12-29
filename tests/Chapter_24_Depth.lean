import CLRSLean.FourthEdition.Chapter_24

open CLRS.Chapter26 CLRS.Chapter26.SparseEK

private def pairNet (rev : Bool) : FlowNetwork Bool where
  s := false
  t := true
  c u v := if u = v then 0 else if u then (if rev then 7 else 0) else 2
  hc_nonneg u v := by split_ifs <;> norm_num
  hc_self := by simp
  hs_ne_t := by decide

private def pairInput (rev : Bool) : CapacityInput (pairNet rev) where
  arcs := if rev then [(false,true),(true,false)] else [(false,true)]
  nodup := by cases rev <;> decide
  mem_iff u v := by cases rev <;> cases u <;> cases v <;> norm_num [pairNet]

example : (execute (pairInput false)).work ≤ 260 ∧
    (execute (pairInput true)).work ≤ 1040 ∧ (executeEarly (pairInput true)).work ≤ 1040 := by
  have h1 : (positiveArcs (pairNet false)).card = 1 := (pairInput false).length_eq.symm
  have h2 : (positiveArcs (pairNet true)).card = 2 := (pairInput true).length_eq.symm
  refine ⟨?_,?_,?_⟩
  · simpa [h1] using CLRS.Chapter26.SparseEK.execute_work_bound (pairInput false) (by omega)
  · simpa [h2] using CLRS.Chapter26.SparseEK.execute_work_bound (pairInput true) (by omega)
  · simpa [h2] using CLRS.Chapter26.SparseEK.executeEarly_work_bound (pairInput true) (by omega)

example {G : FlowNetwork Bool} (i : CapacityInput G) (h : i.arcs = []) :
    (execute i).work ≤ 4 ∧ (executeEarly i).work ≤ 4 := by
  have he : (positiveArcs G).card = 0 := by rw [← i.length_eq, h]; rfl
  exact ⟨by simpa using execute_work_empty i he, by simpa using executeEarly_work_empty i he⟩

private def chain : FlowNetwork (Fin 3) where
  s := 0
  t := 2
  c u v := if u.val + 1 = v.val then (if u = 0 then 5 else 2) else 0
  hc_nonneg u v := by split_ifs <;> norm_num
  hc_self := by simp
  hs_ne_t := by decide

private def two : Flow (Fin 3) chain where
  f u v := if u.val + 1 = v.val then 2 else if v.val + 1 = u.val then -2 else 0
  hcapacity u v := by fin_cases u <;> fin_cases v <;> norm_num [chain]
  hskew_symm u v := by fin_cases u <;> fin_cases v <;> norm_num
  hconservation u hu hv := by
    have h : u = 1 := by change u ≠ 0 at hu; change u ≠ 2 at hv; omega
    subst u
    norm_num [Fin.sum_univ_succ]

example : two.isMaximal ∧ ¬ ∃ S : Finset (Fin 3), chain.s ∈ S ∧ chain.t ∉ S ∧
    (zeroFlow chain).value = ∑ u ∈ S, ∑ v ∈ Sᶜ, chain.c u v := by
  constructor
  · apply (CLRS.Chapter26.Flow.maximal_iff_exists_cut_value_eq two).mpr
    refine ⟨{0,1}, by decide, by decide, ?_⟩
    rw [show ({0,1} : Finset (Fin 3))ᶜ = {2} by decide]
    norm_num [Flow.value, two, chain, Fin.sum_univ_succ]
  · intro h
    have bad := (CLRS.Chapter26.Flow.maximal_iff_exists_cut_value_eq _).mpr h two
    norm_num [Flow.value, two, zeroFlow, chain, Fin.sum_univ_succ] at bad

-- A saturated arc to a dead end leaves positive excess. Its only residual
-- neighbor is the source, whose height is three.
open CLRS.Chapter26.RelabelExecution

private def dead : FlowNetwork (Fin 3) where
  s := 0
  t := 2
  c u v := if u = 0 ∧ v = 1 then 2 else 0
  hc_nonneg u v := by split <;> norm_num
  hc_self u := by fin_cases u <;> simp
  hs_ne_t := by decide

example :
    let h := scannedRelabel (initialPreflow dead) (initialHeight dead) 1
    IsValidHeight (initialPreflow dead) h ∧ 0 < (initialPreflow dead).excess 1 ∧
      h 1 = 4 ∧ h 1 ≤ 5 := by
  intro h
  have residual (i : Fin 3) : (initialPreflow dead).residualEdge 1 i ↔ i = 0 := by
    fin_cases i <;> norm_num [Preflow.residualEdge, Preflow.residualCapacity,
      initialPreflow, initialFunction, dead]
  have hr : ∃ v, (initialPreflow dead).residualEdge 1 v := ⟨0, (residual 0).mpr rfl⟩
  have hv : IsValidHeight (initialPreflow dead) h := by
    unfold h
    rw [scannedRelabel_eq _ _ _ hr]
    exact relabel_validHeight _ _ (initial_valid dead) _ (by decide) (by decide) hr
      (by intro v _; simp [initialHeight, dead])
  have hmin : (scanMinimum (initialPreflow dead) (initialHeight dead) 1
      Finset.univ.toList).1 = (3 : ℕ) := by
    rw [scanMinimum_value]
    apply (List.minimum_eq_coe_iff (m := 3)).mpr
    constructor
    · exact List.mem_map.mpr ⟨0, List.mem_filter.mpr
        ⟨by simp, by simpa using (residual 0).mpr rfl⟩, by simp [initialHeight, dead]⟩
    · intro a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      have he := (residual v).mp (by simpa using (List.mem_filter.mp hv).2)
      simp [he, initialHeight, dead]
  have he : (initialPreflow dead).excess 1 = 2 := by
    simpa [initialPreflow, Preflow.excess, dead] using initialFunction_excess dead 1 (by decide)
  have hp : 0 < (initialPreflow dead).excess 1 := by rw [he]; norm_num
  refine ⟨hv, hp, ?_, ?_⟩
  · simp only [h, scannedRelabel, Function.update_self, hmin]
    exact congrArg (1 + ·) (WithTop.untopD_coe 0 (3 : ℕ))
  simpa using CLRS.Chapter26.height_le_of_overflowing _ h hv 1 (by decide) hp
