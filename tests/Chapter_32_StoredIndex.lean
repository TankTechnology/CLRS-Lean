import CLRSLean.FourthEdition.Chapter_32.Section_32_5_Suffix_Arrays.Index
import CLRSLean.Audit.Axioms

open CLRS.Chapter32 CLRS.Chapter32.SuffixIndex

#assert_axioms CLRS.Chapter32.SuffixIndex.query_spec
#assert_axioms CLRS.Chapter32.SuffixIndex.batch_work

-- Overlaps, empty pattern, long miss and repeated query on the same index.
example : ((batch [1,1,1] [[1,1], [], [1,1,1,1], [1,1]]).2.map Answer.hits) =
    [[1,0], [2,1,0], [], [1,0]] := by native_decide

example : (query (build ([] : List ℕ)) []).trace = [] ∧
    (query (build ([] : List ℕ)) []).hits = [] := by native_decide

example (t : Text ℕ) : t.length ∉ (query (build t) []).hits := by
  rw [query_mem_iff]
  simp

example : (query (build [1,1,1]) [1,1]).trace.length = 4 ∧
    comparisons (query (build [1,1,1]) [1,1]).trace = 7 := by native_decide

example (t : Text ℕ) (ps : List (Text ℕ)) :
    (batch t ps).1 = suffixArrayBuildWork t ∧
    ((batch t ps).2.map Answer.hits) = ps.map (suffixArrayRange t) := by
  refine ⟨rfl, ?_⟩
  simp only [batch, List.map_map]
  exact List.map_congr_left fun p _ => (query_spec t p).1

example (t : Text ℕ) (p : Text ℕ) :
    (batch t [p,p]).1 + ((batch t [p,p]).2.map Answer.work).sum ≤
      t.length * (Nat.log 2 t.length + 1) +
      2 * (2 * (p.length + 1) * (Nat.log 2 t.length + 2) + (suffixArrayRange t p).length) := by
  simpa [two_mul] using batch_work t [p,p]
