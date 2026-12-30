import CLRSLean.Experiments.CatalogUnion
import CLRSLean.Experiments.Dictionary
import CLRSLean.Experiments.Graph
import CLRSLean.Experiments.GraphReplay
import CLRSLean.FourthEdition.Chapter_09
import CLRSLean.Experiments.Objectives
import CLRSLean.FourthEdition.Chapter_10
import CLRSLean.FourthEdition.Chapter_11
import CLRSLean.FourthEdition.Chapter_12
import CLRSLean.FourthEdition.Chapter_13
import CLRSLean.FourthEdition.Chapter_15
import CLRSLean.FourthEdition.Chapter_16
import CLRSLean.FourthEdition.Chapter_18
import CLRSLean.FourthEdition.Chapter_19
import CLRSLean.FourthEdition.Chapter_21
import CLRSLean.FourthEdition.Chapter_33

/-!
# Algorithm experiments

Import this module for the executable collection, integer graph front ends
and the recorded examples used in the reader. The separate root keeps the
reader data pipeline independent of the fourth-edition chapter order.
-/

namespace CLRS.Experiments.Replay

/-- Deterministic offline export. Only the renderer consumes JSON. -/
def labs : List Lab := sorting ++ structures ++ [dictionary] ++ graphs

end CLRS.Experiments.Replay
