import CLRSLean.Chapter_34

namespace CLRS.Chapter34

#check CliqueSym
#check CliqueInstance
#check CliqueInstance.WellFormed
#check CliqueInstance.HasClique
#check encodeCliqueInstance
#check decodeCliqueInstance
#check decode_encodeCliqueInstance
#check encodeCliqueCertificate
#check decodeCliqueCertificate
#check decode_encodeCliqueCertificate
#check GeneralCLIQUE
#check mem_generalCLIQUE_iff
#check cliqueVerifier
#check cliqueVerifier_eq_true_iff
#check mem_generalCLIQUE_iff_exists_certificate
#check generalCLIQUE_polyTimeVerifiable
#check generalCLIQUE_mem_ClassNP
#check occurrenceCliqueInstance
#check cnfSatisfiable_iff_occurrenceCliqueInstance
#check threeCNFToGeneralCliqueMap
#check threeCNFToGeneralCliqueMap_mem_iff
#check Turing.TMClique.threeCNFSat_reducible_to_generalCLIQUE
#check CLIQUE
#check Turing.TMClique.threeCNFSat_reducible_to_CLIQUE
#check generalCircuitSAT_reducible_to_SAT
#check SAT_npHard
#check threeCNFSat_npHard
#check generalCLIQUE_npHard
#check generalCLIQUE_npComplete
#check CLIQUE_npComplete

example : PolyTimeVerifiable CLIQUE := CLIQUE_npComplete.1
example : NPHard CLIQUE := CLIQUE_npComplete.2

end CLRS.Chapter34
