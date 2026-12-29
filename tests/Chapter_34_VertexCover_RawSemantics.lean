import CLRSLean.Chapter_34.Section_34_5_NP_Complete_Problems.VertexCover.RawReduction

#check CLRS.Chapter34.GeneralVERTEXCOVER
#check CLRS.Chapter34.VERTEXCOVER
#check CLRS.Chapter34.canonicalVertexCoverNoInstance
#check CLRS.Chapter34.canonicalVertexCoverNoInstance_not_mem
#check CLRS.Chapter34.cliqueToVertexCoverMap
#check CLRS.Chapter34.cliqueToVertexCoverMap_mem_VERTEXCOVER_iff

#print axioms CLRS.Chapter34.cliqueToVertexCoverMap_mem_VERTEXCOVER_iff

open CLRS.Chapter34

-- The empty raw string is malformed and maps to a rejected encoding.
example : cliqueToVertexCoverMap [] ∉ VERTEXCOVER :=
  fun h => not_mem_generalCLIQUE_of_decode_none (input := []) rfl
    ((cliqueToVertexCoverMap_mem_VERTEXCOVER_iff []).mp h)

example (I : CliqueInstance) :
    cliqueToVertexCoverMap (encodeCliqueInstance I) ∈ VERTEXCOVER ↔
      I.WellFormed ∧ I.HasClique :=
  (cliqueToVertexCoverMap_mem_VERTEXCOVER_iff _).trans
    (encodeCliqueInstance_mem_generalCLIQUE_iff I)
