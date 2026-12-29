import CLRSLean.FourthEdition.Chapter_16.Section_16_4_Dynamic_Tables.Section_16_4_Mutable_Array_Tables
import CLRSLean.FourthEdition.Chapter_19.Section_19_4_Analysis.CostedExecution

open CLRS

-- Live length and logical capacity may differ.
example :
    let s : Chapter17.ArrayTable Nat := ⟨#[], 0, by decide⟩
    let t := ((s.insert 1).insert 2).insert 3
    t.elements.size = 3 ∧ t.capacity = 4 := by decide

-- The union-find counter starts after initialization.
example (n : Nat) : (Chapter21.Analysis.Costed.run (Chapter21.Analysis.Costed.Machine.initial n) []).cost = 0 := rfl
