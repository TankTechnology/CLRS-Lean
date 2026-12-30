import CLRSLean.Experiments.Flow.Bounds
import CLRSLean.Experiments.Flow.Data
import CLRSLean.Experiments.Replay

/-!
# Reading flow and assignment witnesses

The path sequences and pivot choices come from the solvers. A final
frame reports the checkable dual witness separately from the execution.
-/

namespace CLRS.Experiments.Replay

attribute [local instance] Bipartite.sumOrder

private def flowSample (name : String) (n : ℕ) (hn : 1 < n) (es : List EK.Edge) : Sample :=
  let s : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨n-1,by omega⟩
  let g := EK.fromEdges s t (by simp [s,t,Fin.ext_iff]; omega) es
  let run := EK.edmondsKarp g
  let cut := (run.cut.sort (· ≤ ·)).map Fin.val
  let weight := EK.capacity g run.cut
  let text := String.intercalate ", " (es.map fun (i,j,c) => s!"{i} → {j} ({c})")
  let steps := run.events.zipIdx.map fun (e,i) =>
    Frame.mk s!"Augmentation {i+1}" (nums (e.route.map Fin.val))
      s!"Follow this shortest residual path from source to sink. Send {e.amount} units."
  let final := Frame.mk "Source side of the cut" (nums cut)
    s!"No path reaches vertex {t.val}. The capacities leaving these vertices sum to {weight}."
  ⟨name,s!"Source 0 · sink {t.val} · capacities {text}",
    s!"Flow {EK.value g run.state.f} · cut {values cut} · capacity {weight}",steps ++ [final],
    upper run.probes ((EK.budget g + 1) * (n * n ^ 2)) "residual tests" "(C + 1)n³"
      (by simpa only [Fintype.card_fin] using (EK.edmondsKarp_work g).1)⟩

private def assignmentVertex {n : ℕ} : Bipartite.Vertex n n → String
  | .inl i => s!"Row {i.val}"
  | .inr j => s!"Column {j.val}"

private def assignmentSample (name : String) (rows : Assignment.Rows)
    (h : ∀ row ∈ rows, row.length = rows.length) : Sample :=
  let p := Assignment.fromRows rows h
  let run := Assignment.hungarian p
  let s := run.state
  let pairs := Bipartite.pairs s.M.edges
  let ys := Assignment.labelNames s.y
  let steps := run.events.zipIdx.map fun (e,i) =>
    Frame.mk s!"Pivot {i+1}" [assignmentVertex e.row,assignmentVertex e.col,s!"Shift {e.delta}"]
      (s!"Inspect {e.scan} column slacks. " ++ if e.augmented then
        "The column was free. Augment along the alternating path."
      else "Follow the matched column back to its row and grow the tree.")
  let final := Frame.mk "Compare the two objectives" [s!"Rows {ys.1}",s!"Columns {ys.2}"]
    s!"The two label sums add up to {Assignment.dual p s.y}. Every matched edge is tight."
  let answer := String.intercalate ", " (pairs.map fun (i,j) => s!"{i} → {j}")
  ⟨name,s!"Costs by row {rows}",s!"{answer} · minimum cost {Assignment.primal p s.M.edges}",
    steps ++ [final],upper (Assignment.scans run.events) (rows.length ^ 3)
      "column slack inspections" "n³" (by
        simpa [run,p,Assignment.fromRows,Assignment.square,Bipartite.graph] using
          (Assignment.hungarian_work p).1)⟩

def flowLabs : List Lab := [
  ⟨"edmonds-karp","Can an augmentation undo an earlier choice?",
    "The last search gives a cut whose capacity equals the flow value. A residual path may use a reverse arc. C is the total capacity leaving the source.",
    [flowSample "Three augmentations" 4 (by decide)
       [(0,1,3),(0,2,2),(1,2,1),(1,3,2),(2,3,3)],
     flowSample "Reverse an earlier arc" 6 (by decide)
       [(0,1,1),(0,2,1),(1,3,1),(1,4,1),(2,3,1),(3,5,1),(4,5,1)],
     flowSample "Zero capacity at the sink" 3 (by decide) [(0,1,3),(1,2,0)]]⟩,
  ⟨"hungarian","How can a set of labels certify a minimum-cost assignment?",
    "Each row and column pair has combined label at most its cost. Matched pairs attain equality. At termination the labels and matching give identical totals.",
    [assignmentSample "Competing for one column" [[4,1,3],[2,0,5],[3,2,2]] (by decide),
     assignmentSample "Every assignment ties" [[2,2],[2,2]] (by decide),
     assignmentSample "Signed costs" [[-3,-1,1],[-2,0,4],[5,3,-4]] (by decide)]⟩]

end CLRS.Experiments.Replay
