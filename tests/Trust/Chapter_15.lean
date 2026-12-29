import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_15

/-! # Chapter 15 flagship trust surface -/

#check CLRS.ActivitySelection.activitySelection_correct
#check CLRS.ActivitySelection.greedySelectIterative_eq_greedySelect
#check CLRS.ActivitySelection.greedySelectIterativeCost_steps
#check CLRS.GreedyMeta.activityGsolve_eq_greedySelect
#check CLRS.HuffmanV2.huffmanOfFreqs_correct
#check CLRS.HuffmanV2.textbookCost_eq_cost
#check CLRS.HuffmanV2.lemma15_2_greedy_choice
#check CLRS.HuffmanV2.lemma15_3_optimal_substructure
#check CLRS.HuffmanV2.huffmanOfFreqsComparisons_le_quadratic
#check CLRS.HuffmanV2.heapHuffmanOfFreqs_eq
#check CLRS.HuffmanV2.heapHuffmanOfFreqs_correct
#check CLRS.HuffmanV2.heapHuffmanOfFreqs_work_le_nlogn
#check CLRS.Caching.fifo_optimal
#check CLRS.Caching.fifo_optimal_from_empty
#check CLRS.Caching.fifo_optimal_after_compulsory_fill
#check CLRS.Caching.Belady.execute_schedule
#check CLRS.Caching.Belady.execute_of_fits
#check CLRS.Caching.Belady.execute_optimal
#check CLRS.Caching.Belady.execute_isLeast
#check CLRS.Caching.Belady.lru_le_belady

#assert_axioms CLRS.ActivitySelection.activitySelection_correct
#assert_axioms CLRS.ActivitySelection.greedySelectIterative_eq_greedySelect
#assert_axioms CLRS.ActivitySelection.greedySelectIterativeCost_steps
#assert_axioms CLRS.GreedyMeta.activityGsolve_eq_greedySelect
#assert_axioms CLRS.HuffmanV2.huffmanOfFreqs_correct
#assert_axioms CLRS.HuffmanV2.textbookCost_eq_cost
#assert_axioms CLRS.HuffmanV2.lemma15_2_greedy_choice
#assert_axioms CLRS.HuffmanV2.lemma15_3_optimal_substructure
#assert_axioms CLRS.HuffmanV2.huffmanOfFreqsComparisons_le_quadratic
#assert_axioms CLRS.HuffmanV2.heapHuffmanOfFreqs_eq
#assert_axioms CLRS.HuffmanV2.heapHuffmanOfFreqs_correct
#assert_axioms CLRS.HuffmanV2.heapHuffmanOfFreqs_work_le_nlogn
#assert_axioms CLRS.Caching.fifo_optimal
#assert_axioms CLRS.Caching.fifo_optimal_from_empty
#assert_axioms CLRS.Caching.fifo_optimal_after_compulsory_fill
#assert_axioms CLRS.Caching.Belady.execute_schedule
#assert_axioms CLRS.Caching.Belady.execute_of_fits
#assert_axioms CLRS.Caching.Belady.execute_optimal
#assert_axioms CLRS.Caching.Belady.execute_isLeast
#assert_axioms CLRS.Caching.Belady.lru_le_belady

example :
    CLRS.ActivitySelection.activitySelection
      [{ start := 0, finish := 2 }, { start := 1, finish := 4 },
        { start := 3, finish := 5 }] =
      [{ start := 0, finish := 2 }, { start := 3, finish := 5 }] := by
  norm_num [CLRS.ActivitySelection.activitySelection, CLRS.ActivitySelection.greedySelect,
    CLRS.ActivitySelection.activitiesAfter, CLRS.ActivitySelection.Before]

#check CLRS.Caching.cacheSeq_empty_card_one_after_first
#assert_axioms CLRS.Caching.cacheSeq_empty_card_one_after_first

open CLRS.Caching CLRS.Caching.Belady CLRS.OnlineCaching in
example {k cost : Nat} {xs : List Page} {F : Finset Page}
    (hk : 0 < k) (h : Schedule k ∅ xs F cost) : (execute k xs).misses ≤ cost :=
  CLRS.Caching.Belady.execute_optimal hk h

-- §15.1 An activity-selection problem
#assert_axioms CLRS.ActivitySelection.greedySelectIterative_maxCardinality
open CLRS.ActivitySelection in
example {xs : List Activity} :
    FinishSorted xs →
      TextbookInput xs →
        MaxCardinality xs
          (greedySelectIterative xs) :=
  CLRS.ActivitySelection.greedySelectIterative_maxCardinality

-- §15.2 Elements of the greedy strategy
#assert_axioms CLRS.GreedyMeta.gsolve_optimal
open CLRS.GreedyMeta in
example {Elem Sol P : Type} (gp : GreedyProblem Elem Sol P) (p : P) :
    gp.optimal p (gsolve gp p) :=
  CLRS.GreedyMeta.gsolve_optimal gp p

-- §15.3 Huffman codes
open CLRS.HuffmanV2 in
example (xs : List (ℕ × ℕ)) :
    (List.map Prod.fst xs).Nodup →
      (∀ p ∈ xs, p.2 > 0) →
        xs ≠ [] →
          (heapHuffmanOfFreqsWithCost xs).value =
              huffmanOfFreqs xs ∧
            (∀ (symbol : ℕ),
                freqOf symbol
                    (heapHuffmanOfFreqsWithCost xs).value =
                  tableFreq xs symbol) ∧
              optimum (heapHuffmanOfFreqsWithCost xs).value ∧
                (heapHuffmanOfFreqsWithCost xs).work ≤
                  xs.length * (4 * (Nat.log 2 (xs.length + 1) + 1)) :=
  CLRS.HuffmanV2.heapHuffmanOfFreqs_correct xs

open CLRS.HuffmanV2 in
example (xs : List (ℕ × ℕ)) :
    (heapHuffmanOfFreqsWithCost xs).work ≤
      xs.length * (4 * (Nat.log 2 (xs.length + 1) + 1)) :=
  CLRS.HuffmanV2.heapHuffmanOfFreqs_work_le_nlogn xs

-- §15.1
#assert_axioms CLRS.ActivitySelection.finishSorted_greedyChoiceCertificate
example :
    ∀ {a : CLRS.ActivitySelection.Activity} {rest selected : List CLRS.ActivitySelection.Activity},
      CLRS.ActivitySelection.FinishSorted (a :: rest) →
        selected.Sublist (CLRS.ActivitySelection.activitiesAfter a rest) →
          CLRS.ActivitySelection.GreedyChoiceCertificate (a :: rest)
            (CLRS.ActivitySelection.activitiesAfter a rest) selected a :=
  CLRS.ActivitySelection.finishSorted_greedyChoiceCertificate

-- §15.3
#assert_axioms CLRS.HuffmanV2.MinHeap.extractMin_spec
example :
    ∀ {params : CLRS.HuffmanV2.HeapParams} {h : CLRS.HuffmanV2.MinHeap params} {e : CLRS.HuffmanV2.HeapEntry}
      {h' : CLRS.HuffmanV2.MinHeap params},
      h.extractMin = Option.some (e, h') →
        (e :: h'.data).Perm h.data ∧ h'.data.length + 1 = h.data.length ∧ ∀ u ∈ h.data, e.PriorityLE u :=
  CLRS.HuffmanV2.MinHeap.extractMin_spec

-- §15.3
example :
    ∀ (t : CLRS.HuffmanV2.HuffTree),
      CLRS.HuffmanV2.consistent t → CLRS.HuffmanV2.textbookCost t = CLRS.HuffmanV2.cost t :=
  CLRS.HuffmanV2.textbookCost_eq_cost

-- §15.4
example :
    ∀ {k : ℕ},
      0 < k →
        ∀ (xs : List CLRS.Caching.Page),
          CLRS.OnlineCaching.lruMissesGo k [] xs ≤ k * (CLRS.Caching.Belady.execute k xs).misses + k :=
  CLRS.Caching.Belady.lru_le_belady

-- §15.4
#assert_axioms CLRS.Caching.exchange_trace
example :
    ∀ {C₀ : Finset CLRS.Caching.Page} {σ : List CLRS.Caching.Page} (T : CLRS.Caching.LegalTrace C₀ σ),
      ∀ t < σ.length,
        CLRS.Caching.TraceAgreesWithFIF T t →
          T.cache (t + 1) ≠ CLRS.Caching.cacheSeq (CLRS.Caching.fifoPolicy σ) C₀ σ (t + 1) →
            ∃ T' : CLRS.Caching.LegalTrace C₀ σ,
              CLRS.Caching.TraceAgreesWithFIF T' (t + 1) ∧
                CLRS.Caching.traceMisses T' ≤ CLRS.Caching.traceMisses T :=
  CLRS.Caching.exchange_trace

-- §15.4
#assert_axioms CLRS.Caching.Belady.IndexedEviction.execute_correct
example :
    ∀ {k : ℕ},
      0 < k →
        ∀ (xs : List CLRS.Caching.Page),
          have r := CLRS.Caching.Belady.IndexedEviction.execute k xs;
          r.result = CLRS.Caching.Belady.execute k xs ∧
            r.states = CLRS.Caching.Belady.IndexedEviction.reference k ∅ xs ∧
              r.preprocessOps = 2 * xs.length ∧ r.priorityOps ≤ 3 * xs.length :=
  CLRS.Caching.Belady.IndexedEviction.execute_correct

-- §15.4
#assert_axioms CLRS.Caching.Belady.IndexedEviction.execute_optimal
example :
    ∀ {k : ℕ},
      0 < k →
        ∀ (xs : List CLRS.Caching.Page),
          IsLeast {c | ∃ F, CLRS.OnlineCaching.Schedule k ∅ xs F c}
            (CLRS.Caching.Belady.IndexedEviction.execute k xs).result.misses :=
  CLRS.Caching.Belady.IndexedEviction.execute_optimal
