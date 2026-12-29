import Mathlib
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.S1_Cache_Model
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.S2_Farthest_In_Future
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.S3_Optimality
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.EmptyStart
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.Capacity

/-!
# 15.4. Offline caching

This section formalizes the offline caching problem of CLRS §15.4 and the
farthest-in-future (Belady) eviction policy: the cache model with policies,
hits and misses, the next-use function, the farthest-in-future selection, and
the finite-trace exchange proof that the policy is optimal.

Main results:

- `Belady.execute k σ` computes misses and final residents from an empty cache.
- `Belady.execute_isLeast` proves that this cost is achieved and minimal over
  all §27.3 schedules at any positive capacity, including traces too short to
  fill the cache. `Belady.execute_of_fits` counts first loads exactly whenever
  the distinct pages fit.
- `Belady.lru_le_belady` compares the actual LRU miss count to that optimum.
- `Policy` / `Policy.step` / `misses`: the caching model (CLRS §15.4)
- `nextUse`: the next request position of a page at or after a position
- `Farther`: the "at least as far in the future" order
- `farthestInFuture cache σ i`: the resident page whose next use is farthest
- `fifoPolicy σ`: the farthest-in-future eviction policy
- `fifo_step_of_mem` / `fifo_step_fault`: the policy's cache transitions
- `LegalTrace`: a policy-independent certificate for a legal cache execution
- `fifo_optimal`: optimality for every nonempty eviction-phase cache
- `fifo_optimal_from_empty`: optimality from the literal empty cache in the
  capacity-one core execution, including the compulsory first miss
- `fifo_optimal_after_compulsory_fill`: the capacity-independent bridge from a
  common compulsory-fill phase to the verified eviction phase

Completion boundary:

- The capacity-dependent execution counts misses, including compulsory loads.
  With a free slot it keeps every resident. At capacity it evicts a page with
  the latest next use, giving priority to pages never requested again.
  `compulsoryFillCost` remains a separate arithmetic lemma with supplied inputs.
  Pointer-level mutation, RAM costs and hardware caching are outside this model.

Notation conventions used in this section:

- `C` : cache (a `Finset Page` of resident pages)
- `σ` : request sequence
- `i` : position of the fault
- `π` : eviction policy

## Implementation details

The section is split into the following sub-modules:

* [Cache Model](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/S1_Cache_Model/)
* [Farthest-In-Future Eviction](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/S2_Farthest_In_Future/)
* [Optimality](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/S3_Optimality/)
* [Arbitrary capacity](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Capacity/)
* [Capacity-one empty start](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/EmptyStart/)
* [Optimality proof overview](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/)
* [Trace-coupling proof](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/Trace/)
* [Legal cache traces](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/Trace/A1_LegalTrace/)
* [Exact one-page cache difference](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/Trace/A2_OnePageDiff/)
* [Recursive coupling core](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/Trace/A3_CouplingCore/)
* [Coupling correctness](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/Trace/A4_CouplingCorrect/)
* [One-step FIF exchange](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/Trace/A5_Exchange/)
* [Finite exchange iteration](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/Optimality/Trace/A6_Iteration/)
-/

/-!
## Related proofs and executions

* [Indexed farthest-in-future eviction](CLRSLean/FourthEdition/Chapter_15/Section_15_4_Offline_Caching/IndexedEviction/)
-/
