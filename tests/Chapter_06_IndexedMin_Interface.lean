import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.IndexedMin

open CLRS.IndexedQueue

-- The fourth leaf is padding. Decrease, tie, remove twice and reactivate.
private def t := Heap.build (n := 3) (fun i => some (i.val + 7))
private def u := t.1.change 2 (some 7)
private def v := u.1.change 0 none
private def w := v.1.change 2 none
example : t.1.best = some (0,7) ∧ t.2 = 9 := by decide
example : u.1.best = some (0,7) ∧ u.2 = 3 := by decide
example : v.1.best = some (2,7) ∧ v.2 = 3 := by decide
example : w.1.best = some (1,8) := by decide
example : (w.1.change 1 none).1.best = none := by decide
example : (w.1.change 0 (some 1)).1.best = some (0,1) := by decide
example : (Heap.build (n := 0) (K := ℕ) (fun _ => none)).1.best = none := by decide
example : (t.1.sync (fun _ => some 1) [1,1,2]).2 = 9 := by decide
