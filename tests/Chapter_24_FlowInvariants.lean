import CLRSLean.FourthEdition.Chapter_24
import CLRSLean.FourthEdition.Chapter_25.Section_25_1_Maximum_Bipartite_Matching.FlowExecution.CostedRun

open CLRS.Chapter26

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Any integral feasible matching flow decodes without changing the value.
example {G : BipartiteGraph V} (φ : Flow (V ⊕ Bool) (toFlowNetwork V G)) (h : φ.IsIntegral) :
    ((matchingOfIntegralFlow φ h).size : ℝ) = φ.value :=
  matchingOfIntegralFlow_size φ h

variable {G : FlowNetwork V}

-- The cut capacity is directed outwards, even with positive reverse arcs.
example (φ : Flow V G) (S : Finset V) (hs : G.s ∈ S) (ht : G.t ∉ S) :
    φ.value ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, G.c u v :=
  φ.value_le_cut_capacity φ S hs ht

-- Admissible pushes stay in the preflow domain and preserve valid heights.
example (φ : Preflow V G) (h : V → ℕ) (valid : IsValidHeight φ h)
    (u v : V) (huv : u ≠ v) (δ : ℝ) (h0 : 0 ≤ δ)
    (he : δ ≤ φ.excess u) (hr : δ ≤ φ.residualCapacity u v) (ha : h u = h v + 1) :
    IsValidHeight (pushBy φ u v huv δ h0 he hr) h :=
  pushBy_validHeight φ h valid u v huv δ h0 he hr ha

-- Relabel requires an internal vertex with a nonempty residual neighborhood.
example (φ : Preflow V G) (h : V → ℕ) (valid : IsValidHeight φ h)
    (u : V) (hs : u ≠ G.s) (ht : u ≠ G.t) (hr : ∃ v, φ.residualEdge u v)
    (hp : ∀ v, φ.residualEdge u v → h u ≤ h v) :
    IsValidHeight φ (relabel φ h u hr) :=
  relabel_validHeight φ h valid u hs ht hr hp

namespace FlowBoundary

open CLRS.Chapter26.RelabelExecution

private def directed : FlowNetwork Bool where
  c u v := if u = v then 0 else if u then 7 else 2
  s := false
  t := true
  hc_nonneg := by intro u v; split_ifs <;> norm_num
  hc_self := by simp
  hs_ne_t := by decide

-- The reverse capacity is available only in the opposite direction.
example (φ : Flow Bool directed) : φ.value ≤ 2 := by
  have bound := φ.value_le_cut_capacity φ {false} (by decide) (by decide)
  rw [show ({false} : Finset Bool)ᶜ = {true} by decide] at bound
  simpa [directed] using bound

private def pair : BipartiteGraph Bool where
  L := {false}
  R := {true}
  E := {(false,true)}
  h_disjoint := by decide
  h_cover := by decide
  hE_subset := by decide

private def picked : Matching Bool pair :=
  ⟨{(false,true)}, by decide, by decide, by decide⟩

example : (matchingOfIntegralFlow (zeroFlow (toFlowNetwork Bool pair)) IsIntegral_zero).size = 0 ∧
    (matchingOfIntegralFlow (matchingToFlow picked)
      (CLRS.Matchings.matchingToFlow_integral picked)).size = 1 := by
  have h0 := matchingOfIntegralFlow_size (zeroFlow (toFlowNetwork Bool pair)) IsIntegral_zero
  have h1 := matchingOfIntegralFlow_size (matchingToFlow picked)
    (CLRS.Matchings.matchingToFlow_integral picked)
  rw [matchingToFlow_value, show picked.size = 1 by decide] at h1
  simp only [Flow.value, zeroFlow, Finset.sum_const_zero] at h0
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private lemma terminal (u) (hs : u ≠ directed.s) (ht : u ≠ directed.t) :
    (initialPreflow directed).excess u = 0 := by
  cases u
  · exact (hs rfl).elim
  · exact (ht rfl).elim

example : ((initialPreflow directed).toFlow terminal).isMaximal ∧
    ((initialPreflow directed).toFlow terminal).value = 2 := by
  refine ⟨maximal_of_no_overflow _ _ (initial_valid directed) terminal, ?_⟩
  simp [Flow.value, Preflow.toFlow, initialPreflow, initialFunction, directed]

private def path : FlowNetwork (Fin 3) where
  c u v := if u.val + 1 = v.val then 2 else 0
  s := 0
  t := 2
  hc_nonneg := by intro u v; split <;> norm_num
  hc_self := by simp
  hs_ne_t := by decide

-- On a longer path initialization leaves excess at the internal vertex.
example : IsValidHeight (initialPreflow path) (initialHeight path) ∧
    ¬ (∀ u, u ≠ path.s → u ≠ path.t → (initialPreflow path).excess u = 0) := by
  refine ⟨initial_valid path, fun h => ?_⟩
  have hx := h 1 (by decide) (by decide)
  have he : (initialPreflow path).excess 1 = path.c path.s 1 := by
    simpa [initialPreflow, Preflow.excess] using initialFunction_excess path 1 (by decide)
  rw [he] at hx
  norm_num [path] at hx

-- After relabelling, the two excess units exactly saturate the sink arc.
example : let φ := initialPreflow path
    ∃ (h : Fin 3 → ℕ) (he : 2 ≤ φ.excess 1) (hr : 2 ≤ φ.residualCapacity 1 2),
      IsValidHeight (pushBy φ 1 2 (by decide) 2 (by norm_num) he hr) h ∧
      φ.residualCapacity 1 2 = 2 ∧ ¬ 3 ≤ φ.residualCapacity 1 2 := by
  intro φ
  have he : φ.excess 1 = 2 := by
    simpa [φ, initialPreflow, Preflow.excess, path] using initialFunction_excess path 1 (by decide)
  have hr : φ.residualCapacity 1 2 = 2 := by
    norm_num [φ, Preflow.residualCapacity, initialPreflow, initialFunction, path]
    decide
  have edge : φ.residualEdge 1 2 := by
    unfold Preflow.residualEdge
    rw [hr]
    norm_num
  have someEdge : ∃ v, φ.residualEdge 1 v := ⟨2, edge⟩
  have pre : ∀ v, φ.residualEdge 1 v → initialHeight path 1 ≤ initialHeight path v :=
    fun _ _ => Nat.zero_le _
  let h := relabel φ (initialHeight path) 1 someEdge
  have valid : IsValidHeight φ h :=
    relabel_validHeight φ _ (initial_valid path) 1 (by decide) (by decide) someEdge pre
  have inc : 0 < h 1 := relabel_height_increase φ _ 1 someEdge pre
  have upper := valid.2.2 1 2 edge
  have sink : h 2 = 0 := valid.2.1
  have drop : h 1 = h 2 + 1 := by omega
  exact ⟨h, he.ge, hr.ge, pushBy_validHeight φ h valid 1 2 (by decide) 2
    (by norm_num) he.ge hr.ge drop, hr, by linarith⟩

-- Without the second arc, the only residual neighbor of the internal
-- vertex is the source. Removing the first arc too leaves no witness.
private def deadEnd (capacity : ℝ) (hc : 0 ≤ capacity) : FlowNetwork (Fin 3) where
  c u v := if u = 0 ∧ v = 1 then capacity else 0
  s := 0
  t := 2
  hc_nonneg := by intro u v; split <;> first | exact hc | rfl
  hc_self := by intro u; fin_cases u <;> simp
  hs_ne_t := by decide

example : let G := deadEnd 2 (by norm_num)
    let φ := initialPreflow G
    (∀ v, φ.residualEdge 1 v ↔ v = 0) ∧
    ∃ hr, IsValidHeight φ (relabel φ (initialHeight G) 1 hr) := by
  intro G φ
  have only : ∀ v, φ.residualEdge 1 v ↔ v = 0 := by
    intro v
    fin_cases v <;> norm_num [φ, G, Preflow.residualEdge, Preflow.residualCapacity,
      initialPreflow, initialFunction, deadEnd]
  refine ⟨only, ⟨0, (only 0).mpr rfl⟩, ?_⟩
  exact relabel_validHeight φ _ (initial_valid G) 1 (by decide) (by decide) _
    (fun _ _ => Nat.zero_le _)

example : ¬ ∃ v, (initialPreflow (deadEnd 0 le_rfl)).residualEdge 1 v := by
  simp [Preflow.residualEdge, Preflow.residualCapacity, initialPreflow, initialFunction, deadEnd]

end FlowBoundary
