import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.IndexedEviction

/-!
# LRU versus indexed farthest-in-future

The first request to an empty cache forces a miss. For each phase boundary,
the resident-page argument counts another miss in the suffix of the current
phase through the first request of the next phase. These intervals exclude
the first request of the current phase, so no request is counted twice.
This handles the epoch-boundary issue in the fourth-edition errata on page 805.

The bound compares misses on the same request sequence, including the empty
one. It excludes the work of constructing the offline next-use index.
-/

namespace CLRS.Experiments.OfflineLRU

open CLRS.OnlineCaching
open CLRS.Caching.Belady.IndexedEviction

variable {Page : Type} [DecidableEq Page] {k cost : Nat} {xs : List Page} {F : Finset Page}

/-- Starting empty pays the additional unit in the resident-page estimate. -/
theorem phases_le_misses (hk : 0 < k) (h : Schedule k ∅ xs F cost) :
    (phases k xs).length ≤ cost := by
  cases h with
  | nil => simp [phases, WellFounded.fix_eq]
  | cons C C' p xs F cost _ loads _ _ tail =>
    have hs := Schedule.phases_from_resident hk p xs tail loads
    simpa [Nat.add_comm] using hs

/-- The empty-start bound has no additive startup term. -/
theorem lru_le_schedule (hk : 0 < k) (h : Schedule k ∅ xs F cost) :
    lruMissesGo k [] xs ≤ k * cost :=
  (lru_miss_le_phases k [] xs hk (by simp)).trans
    (Nat.mul_le_mul_left k (phases_le_misses hk h))

/-- Compare the miss counts of both executions against the same scheduling relation. -/
theorem miss_bounds (hk : 0 < k) (requests : List Nat) :
    let opt := (execute k requests).result.misses
    opt ≤ lruMissesGo k [] requests ∧ lruMissesGo k [] requests ≤ k * opt := by
  have best := execute_optimal hk requests
  obtain ⟨_, schedule⟩ := best.1
  refine ⟨?_, lru_le_schedule hk schedule⟩
  let empty : LRUState Nat k := ⟨[], by simp, by simp⟩
  have s := (lruPolicy hk).schedule empty requests
  rw [lruPolicy_misses] at s
  exact best.2 ⟨_, s⟩

end CLRS.Experiments.OfflineLRU
