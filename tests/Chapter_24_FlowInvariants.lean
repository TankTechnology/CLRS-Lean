import CLRSLean.FourthEdition.Chapter_24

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
