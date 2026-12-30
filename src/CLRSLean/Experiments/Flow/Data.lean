import CLRSLean.Experiments.Flow.Hungarian

/-!
# Ordinary input and output for the flow experiments

Networks sum capacities of parallel arcs. The JSON adapter rejects
out-of-range endpoints and self-loops. Rectangular bipartite inputs use
separate index ranges. A square cost list carries its dimension proof.
-/

namespace CLRS.Experiments

attribute [local instance] Bipartite.sumOrder

namespace EK

abbrev Edge := ℕ × ℕ × ℕ

def fromEdges {n : ℕ} (s t : Fin n) (h : s ≠ t) (es : List Edge) : Network (Fin n) where
  cap i j := if i = j then 0 else
    (es.map fun (u,v,c) => if i.val = u ∧ j.val = v then c else 0).sum
  s := s
  t := t
  distinct := h
  diagonal := by simp

end EK

namespace Bipartite

variable {m n : ℕ}

def pairs (E : Finset (Vertex m n × Vertex m n)) : List (ℕ × ℕ) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange n).filter fun j => (.inl i,.inr j) ∈ E).map fun j => (i.val,j.val)

theorem mem_pairs (E : Finset (Vertex m n × Vertex m n)) (i : Fin m) (j : Fin n) :
    (i.val,j.val) ∈ pairs E ↔ (.inl i,.inr j) ∈ E := by
  simp [pairs,Fin.val_inj]

def fromEdges (m n : ℕ) (es : List (ℕ × ℕ)) :=
  graph m n fun i j => decide ((i.val,j.val) ∈ es)

theorem mem_fromEdges (m n : ℕ) (es : List (ℕ × ℕ)) (i : Fin m) (j : Fin n) :
    (Sum.inl i,Sum.inr j) ∈ (fromEdges m n es).E ↔ (i.val,j.val) ∈ es := by
  simp [fromEdges,graph]

end Bipartite

namespace Assignment

abbrev Rows := List (List ℤ)

def fromRows (rows : Rows) (h : ∀ row ∈ rows, row.length = rows.length) :=
  square rows.length fun i j =>
    (rows.get i).get ⟨j.val, by rw [h _ (List.get_mem _ _)]; exact j.isLt⟩

theorem fromRows_weight (rows : Rows) (h : ∀ row ∈ rows, row.length = rows.length)
    (i j : Fin rows.length) :
    (fromRows rows h).w (.inl i) (.inr j) =
      (rows.get i).get ⟨j.val, by rw [h _ (List.get_mem _ _)]; exact j.isLt⟩ := rfl

def labelNames {n : ℕ} (y : Bipartite.Vertex n n → ℤ) :=
  ((List.finRange n).map fun i => y (.inl i), (List.finRange n).map fun j => y (.inr j))

end Assignment
end CLRS.Experiments
