import CLRSLean.FourthEdition
import CLRSLean.Audit.Axioms

/-!
# Clients for the six priority family statements

These examples check the boundaries of existing declarations. Each client uses
the original hypotheses and proof term. The accompanying counterexamples show
why particular premises and units matter.
-/

namespace FamilyReview.Priority

#assert_axioms CLRS.Caching.exists_fully_agreeing_trace
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.execute_correct
#assert_axioms CLRS.MST.ExecutablePrim.ArrayPrim.execute_cost_bound_vertices
#assert_axioms CLRS.MST.StatefulKruskal.totalWork_le_forty_mul_edge_log
#assert_axioms CLRS.AssignmentProblem.Problem.innerLoop
#assert_axioms CLRS.OnlineCaching.caching_no_c_competitive

section Eviction
open CLRS.Caching

-- §15.4. Evict 0 just before its next request, then evict 1.
private def wasteful : LegalTrace {0, 1} [2, 0] where
  cache t := if t = 0 then {0, 1} else if t = 1 then {2, 1} else {0, 2}
  evict t := t
  init := rfl
  step := by
    intro t ht
    change t < 2 at ht
    interval_cases t <;> decide +kernel
  evict_mem := by
    intro t ht
    change t < 2 at ht
    interval_cases t <;> decide +kernel

-- Full agreement forces an actual improvement on this input, including the intermediate state.
example : ∃ T : LegalTrace {0, 1} [2, 0],
    TraceAgreesWithFIF T 2 ∧ T.cache 1 = {2, 0} ∧
    traceMisses T ≤ traceMisses wasteful ∧ traceMisses T < traceMisses wasteful := by
  obtain ⟨T, agree, bound⟩ := CLRS.Caching.exists_fully_agreeing_trace wasteful
  have evict : farthestInFuture {0, 1} [2, 0] 0 = 1 := by
    have hm : farthestInFuture {0, 1} [2, 0] 0 ∈ ({0, 1} : Finset Page) :=
      mem_farthestInFuture (by simp)
    have hf := farthestInFuture_max (cache := {0, 1}) (σ := [2, 0]) (i := 0)
      (p := 1) (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · rw [h] at hf
      exact False.elim hf
    · exact h
  have mid : T.cache 1 = {2, 0} := by
    rw [agree 1 (by decide)]
    simp [cacheSeq, Policy.step, fifoPolicy, evict]
    decide +kernel
  refine ⟨T, agree, mid, bound, ?_⟩
  simp [traceMisses, traceFaultAt, Finset.sum_range_succ, T.init, mid, wasteful]

end Eviction

section Spanning
open CLRS.MST CLRS.MST.ExecutablePrim Finset

private def pairGraph : FiniteGraph (Fin 2) (Fin 1) where
  src := fun _ => 0
  dst := fun _ => 1
  vertices := univ
  edges := univ
  src_mem := by simp
  dst_mem := by simp

private def pairRows : ArrayPrim.Adjacency pairGraph where
  rows := #v[[(1, 0)], [(0, 0)]]
  represents := by
    intro u
    fin_cases u <;> decide +kernel

private def oracle : ComponentOracle pairGraph.toGraph where
  component A root := if A.Nonempty then univ else {root}
  mem_self := by intro A root; split <;> simp
  closed_src := by intro A root e he _; simp [show A.Nonempty from ⟨e, he⟩]
  closed_dst := by intro A root e he _; simp [show A.Nonempty from ⟨e, he⟩]

private theorem exactOracle : ExactComponentOracle pairGraph.toGraph oracle := by
  intro A u v
  rcases A.eq_empty_or_nonempty with h | ⟨e, he⟩
  · subst A
    simp [oracle, Graph.connected_empty_iff, eq_comm]
  · simp only [oracle, if_pos (show A.Nonempty from ⟨e, he⟩), mem_univ, true_iff]
    have hc := Graph.connected_of_mem_edge (G := pairGraph.toGraph) he
    fin_cases u <;> fin_cases v
    all_goals first | exact Graph.connected_refl _ _ _ | exact hc | exact Graph.connected_symm hc

private theorem spanning : pairGraph.Spans pairGraph.edges := by
  intro u _ v _
  exact (exactOracle _ _ _).mp (by simp [oracle, pairGraph])

-- §21.2. One run with a zero-weight edge supplies trace, coverage, and a cell-work ceiling.
example : let r := ArrayPrim.execute pairRows (fun _ => 0) 1
    r.edges = [0] ∧ ArrayPrim.cellWork r = 18 ∧
    pairGraph.PrimTrace oracle (fun _ => 0) 1 r.edges ∅ ∧
    (0 : Fin 2) ∈ oracle.component (prim r.edges ∅) 1 ∧ ArrayPrim.cellWork r ≤ 24 := by
  obtain ⟨trace, cover⟩ := CLRS.MST.ExecutablePrim.ArrayPrim.execute_correct
    pairRows oracle (fun _ => 0) 1 exactOracle (by simp [pairGraph]) (by simp [pairGraph]) spanning
  have cost := CLRS.MST.ExecutablePrim.ArrayPrim.execute_cost_bound_vertices
    pairRows (fun _ => 0) 1 rfl
  exact ⟨by decide +kernel, by decide +kernel, trace, cover (by simp [pairGraph]), by simpa [pairGraph] using cost⟩

-- Storage still spans Fin 2 when the graph records only vertex 0.
private def sparse : FiniteGraph (Fin 2) (Fin 0) where
  src := Fin.elim0
  dst := Fin.elim0
  vertices := {0}
  edges := ∅
  src_mem := by simp
  dst_mem := by simp

private def sparseRows : ArrayPrim.Adjacency sparse where
  rows := #v[[], []]
  represents := by intro u; fin_cases u <;> simp [sparse]

example : sparse.vertices ≠ univ ∧
    ArrayPrim.cellWork (ArrayPrim.execute sparseRows Fin.elim0 0) = 9 ∧
    2 * sparse.vertices.card * sparse.vertices.card + 5 * sparse.vertices.card +
      6 * sparse.edges.card < ArrayPrim.cellWork (ArrayPrim.execute sparseRows Fin.elim0 0) :=
  by decide +kernel

-- The one-edge spanning tree fails the edge-count premise. A second scan of
-- the same edge satisfies it because this estimate counts list entries.
example : pairGraph.Spans pairGraph.edges ∧ ¬2 ≤ pairGraph.edges.card ∧
    CLRS.Chapter21.Analysis.inverseAckermann 2 ≤ 2 ∧
    StatefulKruskal.totalWork pairGraph.toGraph [0, 0] ≤ 160 := by
  have ha : CLRS.Chapter21.Analysis.inverseAckermann 2 ≤ 1 + 1 :=
    CLRS.Chapter21.Analysis.inverseAckermann_minimal (by simp)
  exact ⟨spanning, by simp [pairGraph], ha,
    CLRS.MST.StatefulKruskal.totalWork_le_forty_mul_edge_log pairGraph.toGraph [0, 0]
      le_rfl ha⟩

-- Three vertices and three scan entries meet the first numerical condition
-- but the chosen inverse starts at one and exceeds the second threshold.
open CLRS.Chapter21.Analysis in
example : let edges := [0, 1, 2]
    3 ≤ edges.length ∧ ¬inverseAckermann 3 ≤ edges.length.log2 + 1 := by
  refine ⟨le_rfl, ?_⟩
  change ¬inverseAckermann 3 ≤ 2
  intro h
  have hsmall : inverseAckermann 3 - 1 ≤ 1 := by omega
  have bad : 3 < ack 1 1 :=
    (inverseAckermann_pred_spec 3).trans_le (ack_mono_left 1 hsmall)
  simp at bad

end Spanning

section Assignment
open CLRS.Chapter26 CLRS.AssignmentProblem CLRS.AssignmentProblem.Problem

private def single : Problem Bool where
  G := ⟨{true}, {false}, by decide, by decide, {(true, false)}, by decide⟩
  w _ _ := 7
  h_complete := by decide
  h_eq_card := by decide

-- §25.3. Any successful augmentation here requires a change of labels.
example : ∃ M y, single.Feasible y ∧ single.IsTightMatching y M ∧
    M.size = 1 ∧ single.Optimal M ∧ y true + y false = 7 := by
  let start := Matching.empty single.G
  let tree : single.HungarianTree 0 start :=
    initialTree true (by decide) (by simp [start, Matching.IsUnmatchedLeft, Matching.empty])
  obtain ⟨M, y, feasible, tight, gain⟩ :=
    CLRS.AssignmentProblem.Problem.innerLoop single start 0 tree
      (by norm_num [Feasible, single]) (by simp [IsTightMatching, start, Matching.empty])
  have perfect : M.Perfect := gain
  have present : false ∈ M.matchedRight := by
    rw [perfect_matchedRight_eq single M perfect]
    decide
  obtain ⟨l, hl⟩ := (M.mem_matchedRight_iff false).mp present
  have hl' := M.mem_L_of_isMatchedLeft (l := l) ⟨false, hl⟩
  have : l = true := Finset.mem_singleton.mp hl'
  subst l
  exact ⟨M, y, feasible, tight, gain, perfect_tight_optimal single feasible M perfect tight,
    tight (true, false) hl⟩

end Assignment

open CLRS.OnlineCaching in
-- §27.3. The finite lower bound gives a legal competitor at the same horizon.
example : let A : Algorithm (Fin 3) 2 := flushAlgorithm (by decide)
    let xs := advSeq A 8
    xs.length = 8 ∧ misses A ∅ xs = 8 ∧
      ∃ F c, Schedule 2 ∅ xs F c ∧ c ≤ 7 := by
  intro A xs
  have on : misses A ∅ xs = 8 := advSeq_misses A 8
  have gap := CLRS.OnlineCaching.caching_no_c_competitive 2 (by decide) A 1 (by decide)
  change 1 * offMisses ∅ (phases 2 xs) < misses A ∅ xs at gap
  refine ⟨advSeq_length A 8, on, _, _, offline_schedule_valid (by decide : 0 < 2) xs, ?_⟩
  omega

end FamilyReview.Priority
