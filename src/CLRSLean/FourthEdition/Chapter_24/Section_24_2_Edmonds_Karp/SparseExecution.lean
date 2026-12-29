import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.SparseExecution.EarlyStop
import CLRSLean.FourthEdition.Chapter_24.Section_24_2_Edmonds_Karp.SparseExecution.Indexed

/-!
# Residual representations for Edmonds–Karp

The early-stopping algorithm searches sparse adjacency lists. The indexed
implementation pairs the forward and reverse residual records and counts
both writes on a path edge. They attain the same flow value even if their
shortest augmenting paths differ.
-/
