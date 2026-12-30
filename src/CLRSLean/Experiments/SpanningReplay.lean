import CLRSLean.Experiments.Graph.Spanning
import CLRSLean.Experiments.Replay
import CLRSLean.Experiments.Lloyd

/-!
# Spanning trees with tied prices and parallel edges

The edges in the Prim answer occur in growth order. Kruskal reports the
final forest sorted by input identifier. The latter is a result inspection.
-/

namespace CLRS.Experiments.Replay
open Graph CLRS.MST.StatefulKruskal

def treeSample (title : String) (usePrim : Bool) (n : Nat) (es : List Undirected) :
    Option Sample := do
  let (out, m) ← if usePrim then do
      match h : prim n 0 es with
      | none => none
      | some z => some (z.1, upper z.2 ((2*n + 2*es.length) * (Nat.clog 2 n + 2))
          "cells, settlements, incidences and queue frames" "(2n + 2m)(⌈log₂ n⌉ + 2)"
          (prim_count h))
    else do
      match h : kruskal n es with
      | none => none
      | some z => some (z.1, upper z.2 (comparisonSortWork es.length + es.length +
          18 * (es.length + n) * (n + 2))
          "merge comparisons, edge visits and forest work" "sort(m) + m + 18(m + n)(n + 2)"
          ((kruskal_count h).trans (Nat.add_le_add_left
            (Nat.mul_le_mul_left _ (Chapter21.Analysis.inverseAckermann_le_succ n)) _)))
  let edges := es.zipIdx.map fun ((u,v,w),i) => s!"#{i} {u}–{v} ({w})"
  let display := if usePrim then "Growth order" else "Final forest in input ID order"
  let frames := out.zipIdx.map fun (id,i) =>
    Frame.mk (edges.getD id "Missing edge") (nums (out.take (i+1))) display
  let weight := (out.map (fun id => (es.getD id (0,0,0)).2.2)).sum
  return ⟨title, s!"{n} vertices · " ++ String.intercalate ", " edges,
    s!"Edge IDs {values out} · weight {weight}", frames, m⟩

def treeCases (p : Bool) := [
  treeSample "A cheaper crossing" p 4 [(0,1,5),(0,2,2),(1,3,1),(2,1,1),(2,3,7)],
  treeSample "Equal prices" p 4 [(2,3,1),(1,3,1),(0,2,1),(0,1,1)],
  treeSample "Parallel edges and a loop" p 3 [(0,0,0),(0,1,8),(0,1,3),(1,2,1)]].reduceOption

def measuredLabs : List Lab := [
  ⟨"prim", "Which crossing edge grows the tree next?",
   "The selected edges extend a tree from vertex zero. Compare its final weight with Kruskal.",
   treeCases true⟩,
  ⟨"kruskal", "Which edges survive the cycle test?",
   "Inspect the selected identifiers in input order after the run. A self-loop cannot help connect components.",
   treeCases false⟩, lloydLab]

end CLRS.Experiments.Replay
