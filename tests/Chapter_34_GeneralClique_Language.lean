import CLRSLean.Chapter_34.Section_34_4_NP_Completeness_Proofs.GeneralClique.Language

namespace CLRS.Chapter34

private def oneEdgeClique : CliqueInstance where
  vertexCount := 2
  targetSize := 2
  edges := [(0, 1)]

private def duplicateEdgeInstance : CliqueInstance where
  vertexCount := 2
  targetSize := 2
  edges := [(0, 1), (0, 1)]

private theorem oneEdgeClique_hasClique : oneEdgeClique.HasClique := by
  refine ⟨{0, 1}, by decide, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;>
      rcases hv with rfl | rfl <;>
      simp_all [oneEdgeClique, CliqueInstance.Adj]

example : encodeCliqueInstance oneEdgeClique ∈ GeneralCLIQUE := by
  exact (encodeCliqueInstance_mem_generalCLIQUE_iff oneEdgeClique).2
    ⟨by decide, oneEdgeClique_hasClique⟩

-- Repeated normalized records preserve the represented graph.
example : encodeCliqueInstance duplicateEdgeInstance ∈ GeneralCLIQUE := by
  apply (encodeCliqueInstance_mem_generalCLIQUE_iff duplicateEdgeInstance).2
  refine ⟨by decide, ?_⟩
  simpa [CliqueInstance.HasClique, CliqueInstance.Adj, duplicateEdgeInstance, oneEdgeClique]
    using oneEdgeClique_hasClique

-- A loop remains invalid even when the required clique exists without it.
private def loopInstance : CliqueInstance where
  vertexCount := 2
  targetSize := 2
  edges := [(0, 1), (0, 0)]

example : encodeCliqueInstance loopInstance ∉ GeneralCLIQUE := by
  rw [encodeCliqueInstance_mem_generalCLIQUE_iff]
  exact fun h => (by decide : ¬ loopInstance.WellFormed) h.1

example : ([.certificateMark] : List CliqueSym) ∉ GeneralCLIQUE := by
  simp [GeneralCLIQUE, decodeCliqueInstance]

end CLRS.Chapter34
