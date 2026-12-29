import CLRSLean.FourthEdition.Chapter_22.Section_22_1_Bellman_Ford.SourceRelative

/-!
# 22.1. A Bellman–Ford failure certificate

Keep the first violated edge of the last scan. Appending it to the saved
route of its tail gives a walk strictly better than every walk with at most
{lit}`|V| - 1` edges. Hence it repeats a vertex. Removing *any* enclosed
closed walk produces a shorter competitor. The removed part must have
strictly negative weight.

The extraction uses vertex equality and list operations. Real comparisons,
the edge enumeration and the vertex equivalence have the same classical
interpretation as the existing synchronous implementation. The report
separates edge inspections from equality probes in the duplicate search.
It excludes list copies, reversal, address computations and allocations.
-/

namespace CLRS.Chapter24.WeightedGraph

variable {V : Type*}
namespace BellmanFord

/-- Decomposition into a prefix, a repeated vertex, a middle and a suffix. -/
structure Split (V : Type*) where
  start : List V
  vertex : V
  middle : List V
  finish : List V

def Split.walk (c : Split V) := c.start ++ c.vertex :: c.middle ++ c.vertex :: c.finish

def Split.prepend (c : Split V) (v : V) : Split V := {c with start := v :: c.start}

/-- Search the tail for each head until a repetition is found. Charge
one equality test per inspected tail element. -/
def findSplit [DecidableEq V] : List V → Option (Split V) × ℕ
  | [] => (none, 0)
  | v :: vs =>
    let k := vs.idxOf v
    if k < vs.length then
      (some ⟨[], v, vs.take k, vs.drop (k + 1)⟩, k + 1)
    else
      let rest := findSplit vs
      (rest.1.map (·.prepend v), k + rest.2)

theorem findSplit_spec [DecidableEq V] (p : List V) :
    (match (findSplit p).1 with
     | none => p.Nodup
     | some c => c.walk = p) ∧
    2 * (findSplit p).2 ≤ p.length * (p.length - 1) := by
  induction p with
  | nil => simp [findSplit]
  | cons v vs ih =>
    rw [findSplit]
    dsimp only
    by_cases h : vs.idxOf v < vs.length
    · rw [if_pos h]
      constructor
      · have htail := List.take_append_drop (vs.idxOf v) vs
        rw [List.drop_eq_getElem_cons h, List.getElem_idxOf h] at htail
        change v :: (vs.take (vs.idxOf v) ++ v :: vs.drop (vs.idxOf v + 1)) = v :: vs
        rw [htail]
      · simp only [List.length_cons, Nat.add_sub_cancel]
        nlinarith
    · rw [if_neg h]
      have hn : v ∉ vs := fun hm => h (List.idxOf_lt_length_iff.mpr hm)
      rw [List.idxOf_eq_length hn]
      constructor
      · cases hc : (findSplit vs).1 with
        | none =>
          have ht := ih.1
          rw [hc] at ht
          exact List.nodup_cons.mpr ⟨hn, ht⟩
        | some c =>
          have ht := ih.1
          rw [hc] at ht
          exact congrArg (List.cons v) (show c.walk = vs from ht)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        have hmul : vs.length * (vs.length - 1) + vs.length = vs.length * vs.length := by
          cases vs.length <;> simp [Nat.mul_succ]
        nlinarith [ih.2]

/-- The walk from the source may include vertices of the closed walk. -/
structure Failure (V : Type*) where
  entry : V
  path : List V
  cycle : List V

def Split.failure (c : Split V) : Failure V :=
  ⟨c.vertex, c.start ++ [c.vertex], (c.vertex :: c.middle) ++ [c.vertex]⟩

variable [Fintype V] [DecidableEq V] (G : WeightedGraph V)

def Failure.Valid (s : V) (w : Failure V) : Prop :=
  G.IsWalkFrom s w.entry w.path ∧ G.IsWalkFrom w.entry w.entry w.cycle ∧
  walkWeight G.w w.cycle < 0

private theorem split_negative {s t : V} (c : Split V) (hw : G.IsWalkFrom s t c.walk)
    (hlen : c.walk.length ≤ Fintype.card V + 1)
    (hbetter : (walkWeight G.w c.walk : WithTop ℝ) < G.shortestDist s t) :
    c.failure.Valid G s := by
  rcases c with ⟨a,x,b,d⟩
  simp only [Split.walk, Split.failure, Failure.Valid] at *
  have hpre : List.IsChain G.Adj (a ++ x :: b) := hw.chain.left_of_append
  have hprefix : G.IsWalkFrom s x (a ++ [x]) := by
    refine ⟨hpre.prefix ⟨b, by simp⟩, ?_, List.getLast?_concat⟩
    have h := hw.head
    cases a <;> simpa using h
  have hcycle : G.IsWalkFrom x x ((x :: b) ++ [x]) := by
    exact ⟨hw.chain.infix ⟨a,d,by simp⟩,rfl,List.getLast?_concat⟩
  have short : G.IsWalkFrom s t (a ++ x :: d) := by
    refine ⟨hpre.left_of_append.append hw.chain.right_of_append ?_, ?_, ?_⟩
    · intro v hv y hy
      have hyx : x = y := by simpa using hy
      rw [← hyx]
      exact (List.isChain_append.mp hpre).2.2 v hv x (by simp)
    · have h := hw.head
      cases a <;> simpa using h
    · simpa only [List.getLast?_append_of_ne_nil _ (by simp : x :: d ≠ [])] using hw.last
  have hlen' : (a ++ x :: d).length ≤ Fintype.card V - 1 + 1 := by
    simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
  have hlt := WithTop.coe_lt_coe.mp (hbetter.trans_le
    (G.relaxDist_le_walkWeight s (Fintype.card V - 1) t _ short hlen'))
  rw [walkWeight_split G.w (a ++ x :: b) x d,
      show a ++ x :: b ++ [x] = a ++ x :: (b ++ [x]) by simp,
      walkWeight_split G.w a x (b ++ [x]), walkWeight_split G.w a x d] at hlt
  refine ⟨hprefix,hcycle,?_⟩
  rw [List.cons_append]
  linarith

noncomputable section

/-- The final edge traversal keeps the first improving edge, but charges
the same complete scan on success and on failure. -/
def inspect (d : V → WithTop ℝ) : List (V × V) → Option (V × V) × ℕ
  | [] => (none,0)
  | e :: es =>
    let rest := inspect d es
    (if d e.1 + (G.w e.1 e.2 : WithTop ℝ) < d e.2 then some e else rest.1, rest.2 + 1)

theorem inspect_spec (d : V → WithTop ℝ) (es : List (V × V)) :
    ((inspect G d es).1 = none ↔ (check G d es).1 = true) ∧
    (inspect G d es).2 = (check G d es).2 ∧
    ∀ e, (inspect G d es).1 = some e →
      e ∈ es ∧ d e.1 + (G.w e.1 e.2 : WithTop ℝ) < d e.2 := by
  induction es with
  | nil => simp [inspect, check]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    by_cases h : d u + (G.w u v : WithTop ℝ) < d v
    · simp [inspect, check, h, ih.2.1, not_le.mpr h]
    · simp only [inspect, check, h, if_false, Bool.and_eq_true, decide_eq_true_eq,
        le_of_not_gt h, true_and, ih.1, ih.2.1]
      intro e he
      have he' := ih.2.2 e he
      exact ⟨List.mem_cons_of_mem _ he'.1, he'.2⟩

private theorem improved_split (s u v : V) (he : (u,v) ∈ G.edges)
    (h : G.shortestDist s u + (G.w u v : WithTop ℝ) < G.shortestDist s v) :
    let row := (rounds G s (Fintype.card V - 1)).1
    let p := (read row u).route.reverse ++ [v]
    (∃ c, (findSplit p).1 = some c ∧ c.failure.Valid G s) ∧
      2 * (findSplit p).2 ≤ (Fintype.card V + 1) * Fintype.card V := by
  intro row p
  have hd : (read row u).distance = G.shortestDist s u :=
    congrFun (rounds_distances G s (Fintype.card V - 1)) u
  have hn : (read row u).distance ≠ ⊤ := by
    rw [hd]
    intro ht
    rw [ht,top_add] at h
    exact (not_lt_of_ge le_top) h
  obtain ⟨hp, hlen, hw, _⟩ := rounds_valid G s (Fintype.card V - 1) u hn
  have hlast : (read row u).route.reverse.getLast hp.ne_nil = u :=
    Option.some.inj ((List.getLast?_eq_some_getLast hp.ne_nil).symm.trans hp.last)
  have walk : G.IsWalkFrom s v p := IsWalkFrom.append_edge G hp he
  have better : (walkWeight G.w p : WithTop ℝ) < G.shortestDist s v := by
    unfold p
    rw [walkWeight_append_singleton _ _ hp.ne_nil, hlast, WithTop.coe_add, hw, hd]
    exact h
  have size : p.length ≤ Fintype.card V + 1 := by
    have hpos := Fintype.card_pos_iff.mpr (Nonempty.intro s)
    unfold p
    rw [List.length_append, List.length_singleton]
    change (read row u).route.reverse.length ≤ _ at hlen
    omega
  obtain ⟨hs, hc⟩ := findSplit_spec p
  refine ⟨?_, hc.trans (Nat.mul_le_mul size (by omega))⟩
  cases eq : (findSplit p).1 with
  | none =>
    rw [eq] at hs
    have hcard := (show p.Nodup from hs).length_le_card
    exact (better.not_ge (G.relaxDist_le_walkWeight s (Fintype.card V - 1) v p walk
      (by omega))).elim
  | some c =>
    rw [eq] at hs
    have heq : c.walk = p := hs
    exact ⟨c,rfl,split_negative G c (heq.symm ▸ walk) (heq.symm ▸ size) (heq.symm ▸ better)⟩

/-- The table and witness fields are mutually exclusive. The specification
below rules out a failed duplicate search after a strict improvement. -/
structure Report (V : Type*) where
  result : Option (V → WithTop ℝ)
  witness : Option (Failure V)
  visits : ℕ
  probes : ℕ

end
end BellmanFord

open BellmanFord
variable [Fintype V] [DecidableEq V] (G : WeightedGraph V)

/-- A synchronous Bellman–Ford run with a separate certificate on rejection. -/
noncomputable def bellmanFordCertified (s : V) : Report V :=
  let table := rounds G s (Fintype.card V - 1)
  let d := distances table.1
  let final := inspect G d G.edges.toList
  let visits := table.2 + final.2
  match final.1 with
  | none => ⟨some d, none, visits, 0⟩
  | some (u,v) =>
    let cut := findSplit ((read table.1 u).route.reverse ++ [v])
    ⟨none, cut.1.map Split.failure, visits, cut.2⟩

/-- Erasing the failure certificate preserves the old option result and
the exact number of edge visits. -/
theorem bellmanFordCertified_refines (s : V) :
    ((G.bellmanFordCertified s).result, (G.bellmanFordCertified s).visits) =
      G.bellmanFordWithCost s := by
  let table := rounds G s (Fintype.card V - 1)
  let d := distances table.1
  obtain ⟨h, hv, _⟩ := inspect_spec G d G.edges.toList
  unfold bellmanFordCertified bellmanFordWithCost run
  dsimp only
  rw [show distances (rounds G s (Fintype.card V - 1)).1 = d by rfl]
  rw [hv]
  cases he : (inspect G d G.edges.toList).1 with
  | none => simp only [h.mp he, if_true, Option.map_some]; rfl
  | some e =>
    have hc : (check G d G.edges.toList).1 ≠ true := fun ht => by
      have hbad := h.mpr ht
      rw [he] at hbad
      contradiction
    simp only [if_neg hc, Option.map_none]

/-- Failure returns a path to a negative closed walk. The duplicate search
uses at most the triangular number of vertex comparisons on a walk of
at most {lit}`|V| + 1` vertices. Success incurs no extra probes. -/
theorem bellmanFordCertified_spec (s : V) :
    let r := G.bellmanFordCertified s
    (match r.result with
      | some _ => r.witness = none ∧ r.probes = 0
      | none => ∃ w, r.witness = some w ∧ w.Valid G s) ∧
    2 * r.probes ≤ (Fintype.card V + 1) * Fintype.card V := by
  have hd : distances (rounds G s (Fintype.card V - 1)).1 = G.shortestDist s :=
    rounds_distances G s _
  simp only [bellmanFordCertified, hd]
  cases he : (inspect G (G.shortestDist s) G.edges.toList).1 with
  | none => simp
  | some e =>
    rcases e with ⟨u,v⟩
    have hs := (inspect_spec G _ _).2.2 (u,v) he
    obtain ⟨⟨c,hc,hvalid⟩, hcost⟩ := improved_split G s u v (Finset.mem_toList.mp hs.1) hs.2
    exact ⟨⟨c.failure,congrArg (Option.map Split.failure) hc,hvalid⟩,hcost⟩

/-- A reachable negative cycle always yields a concrete saved witness. -/
theorem bellmanFordCertified_failure (s : V) (h : G.ReachableNegativeCycle s) :
    ∃ w, (G.bellmanFordCertified s).witness = some w ∧ w.Valid G s := by
  have hr : (G.bellmanFordCertified s).result = G.bellmanFord s :=
    congrArg Prod.fst (G.bellmanFordCertified_refines s)
  have hs := (G.bellmanFordCertified_spec s).1
  rw [hr,(G.bellmanFord_eq_none_iff s).mpr h] at hs
  exact hs

end CLRS.Chapter24.WeightedGraph
