import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.RunningTime
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMerge.LowerBound.Correctness
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.ParallelMerge.LowerBound.Costs

/-!
# Counted B-tree search with binary routing

A binary lower bound for the successor of the query finds the first strictly
greater key. A single equality test on its predecessor, when present, detects
a hit even with repeated separators. A miss selects the corresponding child.

The searchable page is a list with indexed probes. We count key comparisons
and logical pages visited. Traversal to a list index, address translation and
physical caching are outside these two counters.
-/

namespace CLRS.Chapter18.BTree.BinarySearch

open CLRS.Chapter27

structure Probe where
  index : Nat
  found : Bool
  comparisons : Nat
  deriving Repr, DecidableEq

/-- One less-than comparison per binary probe and at most one equality test. -/
def probe (x : Nat) (ks : List Nat) : Probe :=
  let b := binaryLowerBound ks (x + 1)
  match b.value with
  | 0 => ⟨0, false, b.work⟩
  | i+1 => ⟨i+1, ks[i]? == some x, b.work + 1⟩

private theorem same_boundary {ks : List Nat} (sorted : ks.Pairwise (· ≤ ·)) (x : Nat) :
    (binaryLowerBound ks (x+1)).value = findChild ks x := by
  let i := (binaryLowerBound ks (x+1)).value
  have spec := binaryLowerBound_partition ks (x+1) sorted
  have bound : i ≤ ks.length := spec.index_le_length
  have bound' := findChild_le ks x
  change i = findChild ks x
  rcases lt_trichotomy i (findChild ks x) with h | h | h
  · have hi : i < ks.length := by omega
    have lower := spec.right_ge ks[i] (by
      change ks[i] ∈ ks.drop i
      exact List.mem_iff_getElem?.mpr ⟨0, by simp [hi]⟩)
    have upper := findChild_take_le x ks ks[i] (by
      exact List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt h, List.getElem?_eq_getElem hi]⟩)
    omega
  · exact h
  · have hj : findChild ks x < ks.length := by omega
    have lower := findChild_drop_gt x sorted ks[findChild ks x] (by
      exact List.mem_iff_getElem?.mpr ⟨0, by simp [hj]⟩)
    have upper := spec.left_lt ks[findChild ks x] (by
      exact List.mem_iff_getElem?.mpr ⟨findChild ks x, by
        rw [List.getElem?_take_of_lt h, List.getElem?_eq_getElem hj]⟩)
    omega

/-- A page can be queried correctly without assuming strict ordering. -/
theorem probe_correct {ks : List Nat} (sorted : ks.Pairwise (· ≤ ·)) (x : Nat) :
    (probe x ks).index = findChild ks x ∧
    ((probe x ks).found = true ↔ x ∈ ks) ∧
    (probe x ks).comparisons ≤ Nat.log 2 ks.length + 2 := by
  have work := binaryLowerBound_work_le_log ks (x + 1)
  unfold probe
  dsimp only
  rw [same_boundary sorted]
  cases h : findChild ks x with
  | zero =>
    refine ⟨rfl, ?_, Nat.le.step work⟩
    constructor
    · intro e; contradiction
    · intro hx
      have pos := (findChild_pos_and_pred_eq_of_mem sorted hx).1
      omega
  | succ j =>
    refine ⟨rfl, ?_, Nat.succ_le_succ work⟩
    change (ks[j]? == some x) = true ↔ _
    rw [beq_iff_eq]
    constructor
    · exact fun he => List.mem_iff_getElem?.mpr ⟨j, he⟩
    · intro hx
      simpa [h] using (findChild_pos_and_pred_eq_of_mem sorted hx).2

structure Result where
  found : Bool
  pages : Nat
  comparisons : Nat
  deriving Repr, DecidableEq

/-- Charge one visit for the current page, then follow at most one child. -/
def execute (x : Nat) : BTree → Result
  | node ks cs =>
    let p := probe x ks
    if p.found then ⟨true, 1, p.comparisons⟩
    else match _hc : cs[p.index]? with
      | none => ⟨false, 1, p.comparisons⟩
      | some child =>
        let r := execute x child
        ⟨r.found, 1 + r.pages, p.comparisons + r.comparisons⟩
termination_by tr => heightOf tr
decreasing_by exact heightOf_mem_lt (List.mem_iff_getElem?.mpr ⟨_, _hc⟩)

private theorem path_spec (x t : Nat) (tr : BTree) (root : Bool) (hs : Sorted tr)
    (ho : Occupancy t root tr) :
    (execute x tr).found = searchExec x tr ∧ (execute x tr).pages = searchCost x tr ∧
    (execute x tr).comparisons ≤ (execute x tr).pages * (Nat.log 2 (2*t-1) + 2) := by
  revert root hs ho
  induction tr using searchExec.induct x with
  | case1 ks cs hx =>
    intro root hs ho
    rw [Sorted] at hs
    rw [Occupancy] at ho
    obtain ⟨_, present, charge⟩ := probe_correct hs.1 x
    have budget := charge.trans (Nat.add_le_add_right (Nat.log_mono_right ho.2.1) 2)
    rw [execute, searchCost, searchExec]
    simp [present.mpr hx, hx, budget]
  | case2 ks cs hx child hchild ih =>
    intro root hs ho
    rw [Sorted] at hs
    rw [Occupancy] at ho
    obtain ⟨idx, present, charge⟩ := probe_correct hs.1 x
    have budget := charge.trans (Nat.add_le_add_right (Nat.log_mono_right ho.2.1) 2)
    have hm : child ∈ cs := List.mem_iff_getElem?.mpr ⟨_, hchild⟩
    obtain ⟨answer, count, cost⟩ := ih false (hs.2 _ hm) (ho.2.2.2 _ hm)
    rw [execute]
    simp only [present, hx, ↓reduceIte]
    have hlookup : cs[(probe x ks).index]? = some child := by rw [idx, hchild]
    split
    · rename_i impossible
      rw [hlookup] at impossible
      contradiction
    next u hnext =>
      rw [hlookup] at hnext
      cases hnext
      have found : searchExec x (node ks cs) = searchExec x child := by
        rw [searchExec, if_neg hx]
        split <;> simp_all
      have pages : searchCost x (node ks cs) = 1 + searchCost x child := by
        rw [searchCost, if_neg hx]
        split <;> simp_all
      exact ⟨answer.trans found.symm, (congrArg (1 + ·) count).trans pages.symm, by
        dsimp only
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add budget cost⟩
  | case3 ks cs hx hchild =>
    intro root hs ho
    rw [Sorted] at hs
    rw [Occupancy] at ho
    obtain ⟨idx, present, charge⟩ := probe_correct hs.1 x
    have budget := charge.trans (Nat.add_le_add_right (Nat.log_mono_right ho.2.1) 2)
    rw [execute]
    simp only [present, hx, ↓reduceIte]
    have hlookup : cs[(probe x ks).index]? = none := by rw [idx, hchild]
    split
    · have found : searchExec x (node ks cs) = false := by
        rw [searchExec, if_neg hx]
        split <;> simp_all
      have pages : searchCost x (node ks cs) = 1 := by
        rw [searchCost, if_neg hx]
        split <;> simp_all
      exact ⟨found.symm, pages.symm, by simpa using budget⟩
    next child impossible =>
      rw [hlookup] at impossible
      contradiction

/-- One run returns the same search answer and visit count, with a logarithmic
comparison budget per visited page and a degree-sensitive height bound. -/
theorem execute_correct {t : Nat} (ht : 2 ≤ t) {tr : BTree} (hwf : WellFormed t tr)
    (x : Nat) :
    (execute x tr).found = searchExec x tr ∧
    ((execute x tr).found = true ↔ mem x tr) ∧
    (execute x tr).pages = searchCost x tr ∧
    (execute x tr).pages ≤ Nat.log t ((totalKeys tr + 1) / 2) + 1 ∧
    (execute x tr).comparisons ≤ (execute x tr).pages * (Nat.log 2 (2*t-1) + 2) := by
  obtain ⟨answer, count, cost⟩ := path_spec x t tr true hwf.1 hwf.2.2.1
  refine ⟨answer, by rw [answer, searchExec_true_iff hwf.1 hwf.2.1], count, ?_, cost⟩
  rw [count]
  exact (searchCost_le_height x tr).trans
    (Nat.succ_le_succ (wellFormed_height_log_bound t ht hwf))

end CLRS.Chapter18.BTree.BinarySearch
