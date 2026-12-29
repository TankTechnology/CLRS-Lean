import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_14

/-! # Chapter 14 flagship trust surface -/

#check CLRS.Chapter15.rodCutPlan_optimal
#check CLRS.Chapter15.matrixChainTime_le_cubic
#check CLRS.Chapter15.OBST.obstRoot_optimal

#assert_axioms CLRS.Chapter15.rodCutPlan_optimal
#assert_axioms CLRS.Chapter15.matrixChainTime_le_cubic
#assert_axioms CLRS.Chapter15.OBST.obstRoot_optimal

example : CLRS.Chapter15.rodCutPlan (fun n => n * n) 1 = [1] := by
  norm_num [CLRS.Chapter15.rodCutPlan, CLRS.Chapter15.rodCutFirstCut,
    CLRS.Chapter15.bottomUpRodRevenue, CLRS.Chapter15.rodCutCandidates,
    CLRS.Chapter15.FirstCutValue, CLRS.Chapter15.bestRodCutOf]

#check CLRS.Chapter15.LCSTabulation.execute_row
#assert_axioms CLRS.Chapter15.LCSTabulation.execute_row
#check CLRS.Chapter15.LCSTabulation.execute_row_length
#assert_axioms CLRS.Chapter15.LCSTabulation.execute_row_length
#check CLRS.Chapter15.lcsLengthTabulated_correct
#assert_axioms CLRS.Chapter15.lcsLengthTabulated_correct

example {α : Type} [DecidableEq α] (xs ys : List α) :
    CLRS.Chapter15.lcsLengthTabulated xs ys = CLRS.Chapter15.lcsLength xs ys :=
  CLRS.Chapter15.lcsLengthTabulated_correct xs ys

#check CLRS.Chapter15.lcsLengthTabulated_upper_bound
#assert_axioms CLRS.Chapter15.lcsLengthTabulated_upper_bound
#check CLRS.Chapter15.lcsExecution_cells_bounds
#assert_axioms CLRS.Chapter15.lcsExecution_cells_bounds
#check CLRS.Chapter15.RodExecution.execute_entry
#assert_axioms CLRS.Chapter15.RodExecution.execute_entry
#check CLRS.Chapter15.RodExecution.execute_writes
#assert_axioms CLRS.Chapter15.RodExecution.execute_writes
#check CLRS.Chapter15.rodExecution_candidates_eq
#assert_axioms CLRS.Chapter15.rodExecution_candidates_eq
#check CLRS.Chapter15.rodExecution_candidates_le_quadratic
#assert_axioms CLRS.Chapter15.rodExecution_candidates_le_quadratic
#check CLRS.Chapter15.DPExecution.buildLayers_property
#assert_axioms CLRS.Chapter15.DPExecution.buildLayers_property
#check CLRS.Chapter15.DPExecution.buildLayers_cellWrites
#assert_axioms CLRS.Chapter15.DPExecution.buildLayers_cellWrites
#check CLRS.Chapter15.DPExecution.buildLayers_candidateVisits
#assert_axioms CLRS.Chapter15.DPExecution.buildLayers_candidateVisits
#check CLRS.Chapter15.MatrixChainExecution.execute_get_correct
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_get_correct
#check CLRS.Chapter15.MatrixChainExecution.executePlan_correct
#assert_axioms CLRS.Chapter15.MatrixChainExecution.executePlan_correct
#check CLRS.Chapter15.MatrixChainExecution.execute_cells
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_cells
#check CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits
#check CLRS.Chapter15.OBST.Execution.execute_get_correct
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_get_correct
#check CLRS.Chapter15.OBST.Execution.executePlan_correct
#assert_axioms CLRS.Chapter15.OBST.Execution.executePlan_correct
#check CLRS.Chapter15.OBST.Execution.execute_cells
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_cells
#check CLRS.Chapter15.OBST.Execution.execute_candidateVisits
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_candidateVisits

#check CLRS.Chapter15.MatrixChainExecution.execute_once
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_once
#check CLRS.Chapter15.MatrixChainExecution.execute_state_iff
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_state_iff
#check CLRS.Chapter15.MatrixChainExecution.execute_cells_closed
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_cells_closed
#check CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits_closed
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits_closed
#check CLRS.Chapter15.MatrixChainExecution.execute_cells_bounds
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_cells_bounds
#check CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits_bounds
#assert_axioms CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits_bounds
#check CLRS.Chapter15.MatrixChainExecution.executePlan_cost
#assert_axioms CLRS.Chapter15.MatrixChainExecution.executePlan_cost
#check CLRS.Chapter15.OBST.Execution.execute_once
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_once
#check CLRS.Chapter15.OBST.Execution.execute_state_iff
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_state_iff
#check CLRS.Chapter15.OBST.Execution.execute_cells_closed
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_cells_closed
#check CLRS.Chapter15.OBST.Execution.execute_candidateVisits_closed
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_candidateVisits_closed
#check CLRS.Chapter15.OBST.Execution.execute_cells_bounds
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_cells_bounds
#check CLRS.Chapter15.OBST.Execution.execute_candidateVisits_bounds
#assert_axioms CLRS.Chapter15.OBST.Execution.execute_candidateVisits_bounds
#check CLRS.Chapter15.OBST.Execution.executePlan_cost
#assert_axioms CLRS.Chapter15.OBST.Execution.executePlan_cost

#assert_axioms CLRS.Chapter15.LCSTraceback.execute_correct
#assert_axioms CLRS.Chapter15.LCSTraceback.execute_eq_reconstruct

example {α : Type} [DecidableEq α] (xs ys : List α) :
    let r := CLRS.Chapter15.LCSTraceback.execute xs ys
    CLRS.Chapter15.IsCommonSubsequence xs ys r.seq ∧
    r.seq.length = CLRS.Chapter15.lcsLengthTabulated xs ys ∧
    (∀ zs, CLRS.Chapter15.IsCommonSubsequence xs ys zs → zs.length ≤ r.seq.length) ∧
    r.cells = (xs.length + 1) * (ys.length + 1) ∧
    r.moves + r.seq.length ≤ xs.length + ys.length :=
  CLRS.Chapter15.LCSTraceback.execute_correct xs ys

universe u

-- §14.1 Rod cutting
open CLRS.Chapter15 in
example (price : ℕ → ℕ) (n k : ℕ) :
    k ≤ n →
      arrGet (RodExecution.execute price n).array k =
        bottomUpRodRevenue price k :=
  CLRS.Chapter15.RodExecution.execute_entry price n k

open CLRS.Chapter15 in
example (price : ℕ → ℕ) (n : ℕ) {other : List ℕ} :
    PositivePieces other →
      planLength other = n →
        planValue price other ≤
          planValue price (rodCutPlan price n) :=
  CLRS.Chapter15.rodCutPlan_optimal price n

-- §14.2 Matrix-chain multiplication
open CLRS.Chapter15 in
example (dims : ℕ → ℕ) (N : ℕ) :
    MatrixChainOptimalPlan dims
      (MatrixChainExecution.executePlan dims N).1 :=
  CLRS.Chapter15.MatrixChainExecution.executePlan_correct dims N

-- §14.3 Elements of dynamic programming
#assert_axioms CLRS.Chapter15.DPExecution.buildLayers_correct
open CLRS.Chapter15 in
example {α : Type u} [Inhabited α] (width : ℕ → ℕ) (step : ℕ → Array (Array α) → ℕ → α × ℕ)
    (correct : ℕ → ℕ → α) :
    (∀ (l : ℕ) (rows : Array (Array α)),
        rows.size = l →
          (∀ k < l, ∀ i < width k, DPExecution.get rows k i = correct k i) →
            ∀ i < width l, (step l rows i).1 = correct l i) →
      ∀ (n l : ℕ),
        l < n →
          ∀ i < width l,
            DPExecution.get
                (DPExecution.buildLayers width step n).rows l i =
              correct l i :=
  CLRS.Chapter15.DPExecution.buildLayers_correct width step correct

-- §14.5 Optimal binary search trees
open CLRS.Chapter15 in
example (p q : ℕ → ℕ) (N : ℕ) (other : OBST.BSTPlan 0 N) :
    OBST.expectedCost p q (OBST.Execution.executePlan p q N).1 ≤
      OBST.expectedCost p q other :=
  CLRS.Chapter15.OBST.Execution.executePlan_correct p q N other

universe depthU1

-- §14.1
#assert_axioms CLRS.Chapter15.memoizedRodCut_correct
example :
    ∀ (price : ℕ → ℕ) (n : ℕ) (cache : ℕ → Option ℕ),
      CLRS.Chapter15.ConsistentCache price cache →
        (CLRS.Chapter15.memoizedRodCut price n cache).1 = CLRS.Chapter15.bottomUpRodRevenue price n ∧
          CLRS.Chapter15.ConsistentCache price (CLRS.Chapter15.memoizedRodCut price n cache).2 :=
  CLRS.Chapter15.memoizedRodCut_correct

-- §14.2
example :
    ∀ (dims : ℕ → ℕ) (N : ℕ),
      6 * (CLRS.Chapter15.MatrixChainExecution.execute dims N).candidateVisits = N * (N + 1) * (N + 2) :=
  CLRS.Chapter15.MatrixChainExecution.execute_candidateVisits_closed

-- §14.3
#assert_axioms CLRS.Chapter15.DPExecution.buildLayers_evaluatedStates_nodup
example :
    ∀ {α : Type depthU1} (width : ℕ → ℕ) (step : ℕ → Array (Array α) → ℕ → α × ℕ) (n : ℕ),
      (CLRS.Chapter15.DPExecution.buildLayers width step n).evaluatedStates.Nodup :=
  CLRS.Chapter15.DPExecution.buildLayers_evaluatedStates_nodup

-- §14.5
example :
    ∀ (p q : ℕ → ℕ) (N l i : ℕ),
      l ≤ N →
        i + l ≤ N →
          CLRS.Chapter15.OBST.Execution.CorrectCell p q l i
            (CLRS.Chapter15.DPExecution.get (CLRS.Chapter15.OBST.Execution.execute p q N).rows l i) :=
  CLRS.Chapter15.OBST.Execution.execute_get_correct

-- §14.1
#assert_axioms CLRS.Chapter15.MemoTrace.execute_correct
example :
    ∀ (price : ℕ → ℕ) (n : ℕ) (cache : CLRS.Chapter15.MemoTrace.Cache),
      CLRS.Chapter15.MemoTrace.Correct price n cache (CLRS.Chapter15.MemoTrace.execute price n cache) :=
  CLRS.Chapter15.MemoTrace.execute_correct

-- §14.1
#assert_axioms CLRS.Chapter15.MemoTrace.cold_counts
example :
    ∀ (price : ℕ → ℕ) (n : ℕ),
      have r := CLRS.Chapter15.MemoTrace.execute price n fun _ => Option.none;
      r.computed.length = n + 1 ∧ r.trials = n * (n + 1) / 2 ∧ r.hits + n = n * (n + 1) / 2 :=
  CLRS.Chapter15.MemoTrace.cold_counts
