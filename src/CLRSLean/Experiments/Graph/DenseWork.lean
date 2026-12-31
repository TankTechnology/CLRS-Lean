import CLRSLean.Experiments.Graph.Certificate

/-!
# Measured dense shortest paths

The indexed execution builds an adjacency table, materializes each label row
as a vector and keeps the original order of the pending list. The queue counts
distance comparisons during extraction and equality tests during removal.
Johnson shares one reweighted table between all sources. The refinement proofs
include the distance snapshots, route labels and tie choices of the original
execution.

Work is measured in logical cells and comparisons. A weight callback is one
read. In particular, lookup inside the input parser's weight function, path
copying, allocation and the bit cost of integer arithmetic are separate costs.
-/

namespace CLRS.Experiments.Graph.Dense

attribute [-instance] Int.instConditionallyCompleteLinearOrder

variable {n : Nat}

abbrev Table (n : Nat) := Vector (Vector (Option Int) n) n

private def put (t : Table n) (i j : Fin n) (w : Int) : Table n :=
  t.set i.val ((t.get i).set j.val (some w))

private theorem get_put (t : Table n) (i j u v : Fin n) (w : Int) :
    ((put t i j w).get u).get v =
      if (u,v) = (i,j) then some w else (t.get u).get v := by
  by_cases hi : i = u
  · subst i
    by_cases hj : j = v
    · subst j
      simp [put, Vector.get_eq_getElem]
    · simp [put, Vector.get_eq_getElem, Fin.val_inj, hj, Ne.symm hj]
  · simp [put, Vector.get_eq_getElem, Fin.val_inj, hi, Ne.symm hi]

/-- Each visited arc issues one weight request and one table write. -/
def build (w : Fin n → Fin n → Int) : List (Fin n × Fin n) → Table n × Nat
  | [] => (Vector.replicate n (Vector.replicate n none), 0)
  | (i,j)::es =>
    let tail := build w es
    (put tail.1 i j (w i j), tail.2 + 1)

private theorem get_build (w : Fin n → Fin n → Int) (es : List (Fin n × Fin n))
    (u v : Fin n) :
    (((build w es).1).get u).get v =
      if (u,v) ∈ es then some (w u v) else none := by
  induction es with
  | nil => simp [build]
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    rw [build, get_put, ih]
    by_cases h : (u,v) = (i,j)
    · cases h; simp
    · simp only [List.mem_cons,h, false_or, ↓reduceIte]

theorem build_count (w : Fin n → Fin n → Int) (es : List (Fin n × Fin n)) :
    (build w es).2 = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [build, ih]

/-- Start with the first candidate. A tie keeps the previous winner. -/
private def scan (r : Row (Fin n)) : List (Fin n) → Fin n → Fin n × Nat
  | [], best => (best, 0)
  | v::vs, best =>
    let rest := scan r vs (if (r v).cost < (r best).cost then v else best)
    (rest.1, rest.2 + 1)

private theorem scan_spec (r : Row (Fin n)) (vs : List (Fin n)) (best : Fin n) :
    some (scan r vs best).1 =
      vs.foldl (List.argAux fun a b => (r a).cost < (r b).cost) (some best) ∧
    (scan r vs best).2 = vs.length := by
  induction vs generalizing best with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    simp only [scan,List.foldl_cons,List.argAux,List.length_cons]
    by_cases h : (r v).cost < (r best).cost
    · simpa [h,List.argAux] using And.intro (ih v).1 (congrArg Nat.succ (ih v).2)
    · simpa [h,List.argAux] using And.intro (ih best).1 (congrArg Nat.succ (ih best).2)

/-- Remove the first match, stopping immediately on success. -/
def discard (u : Fin n) : List (Fin n) → List (Fin n) × Nat
  | [] => ([],0)
  | v::vs =>
    if v = u then (vs,1)
    else
      let rest := discard u vs
      (v :: rest.1,rest.2 + 1)

theorem discard_spec (u : Fin n) (vs : List (Fin n)) :
    (discard u vs).1 = vs.erase u ∧ (discard u vs).2 ≤ vs.length := by
  induction vs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons v vs ih =>
    by_cases h : v = u
    · subst v; simp [discard]
    · simp [discard,h,ih.1,ih.2]

/-- The number of unordered pairs in a list of length k. -/
def pairs (k : Nat) := k * (k - 1) / 2

private theorem pairs_succ (k : Nat) : pairs (k+1) = pairs k + k := by
  unfold pairs
  rw [← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_succ]

private def tabulate (f : Row (Fin n)) : Row (Fin n) :=
  let row := Vector.ofFn f
  row.get

private theorem cache_eq (f : Row (Fin n)) : cache (List.finRange n) f = f :=
  funext fun v => cache_get _ _ _ (List.mem_finRange v)

private theorem tabulate_eq (f : Row (Fin n)) : tabulate f = f :=
  funext fun v => Vector.get_ofFn f v

private def first (t : Table n) (s : Fin n) (vs : List (Fin n)) : Dijkstra.State n :=
  let r := tabulate fun v =>
    if v = s then ⟨0,[s]⟩
    else match (t.get s).get v with
      | some w => ⟨↑w,[s,v]⟩
      | none => ⟨⊤,[]⟩
  ⟨vs, ⟨r, [snapshot r], [s.val], n⟩⟩

private def advance (t : Table n) (st : Dijkstra.State n) (u : Fin n)
    (vs : List (Fin n)) : Dijkstra.State n :=
  let r := st.result.row
  let next := tabulate fun v =>
    match (t.get u).get v with
    | some w => improve (r v) (r u) w v
    | none => r v
  ⟨vs, ⟨next, st.result.frames ++ [snapshot next],
    st.result.order ++ [u.val], st.result.work + n⟩⟩

abbrev indexed (g : Network (Fin n)) := (build g.weight g.edges).1

private theorem first_eq (g : Network (Fin n)) (s : Fin n) :
    first (indexed g) s ((List.finRange n).erase s) = Dijkstra.start g s := by
  have hr : (fun v => if v = s then (⟨0,[s]⟩ : Label (Fin n)) else
      match ((indexed g).get s).get v with
      | some w => ⟨↑w,[s,v]⟩
      | none => ⟨⊤,[]⟩) =
      fun v => if v = s then ⟨0,[s]⟩ else
        if (s,v) ∈ g.edges then ⟨↑(g.weight s v),[s,v]⟩ else ⟨⊤,[]⟩ := by
    funext v
    rw [indexed,get_build]
    split_ifs <;> rfl
  simp only [first,Dijkstra.start,tabulate_eq,cache_eq,hr]

private theorem advance_eq (g : Network (Fin n)) (st : Dijkstra.State n) (u : Fin n) :
    advance (indexed g) st u (st.pending.erase u) = Dijkstra.settle g st u := by
  let r := st.result.row
  have hr : (fun v => match ((indexed g).get u).get v with
    | some w => improve (r v) (r u) w v
    | none => r v) = fun v =>
      if (u,v) ∈ g.edges then improve (r v) (r u) (g.weight u v) v else r v := by
    funext v
    rw [indexed,get_build]
    split_ifs <;> rfl
  simp only [r] at hr
  simp only [advance,Dijkstra.settle,tabulate_eq,cache_eq,hr]

/-- A run with counts for the two passes over the pending list. -/
structure Measured (n : Nat) where
  result : Run n
  comparisons : Nat
  removals : Nat

private def loop (t : Table n) : Nat → Dijkstra.State n → Measured n
  | 0, st => ⟨st.result,0,0⟩
  | k+1, st =>
    match st.pending with
    | [] => ⟨st.result,0,0⟩
    | v::vs =>
      let best := scan st.result.row vs v
      let del := discard best.1 (v::vs)
      let later := loop t k (advance t st best.1 del.1)
      ⟨later.result, best.2 + later.comparisons, del.2 + later.removals⟩

private theorem loop_spec (g : Network (Fin n)) (k : Nat) (st : Dijkstra.State n)
    (hk : st.pending.length ≤ k) :
    let out := loop (indexed g) k st
    out.result = (Dijkstra.loop g k st).result ∧
    out.comparisons = pairs st.pending.length ∧
    out.removals ≤ pairs (st.pending.length + 1) := by
  induction k generalizing st with
  | zero =>
    simp [loop,Dijkstra.loop,Nat.eq_zero_of_le_zero hk,pairs]
  | succ k ih =>
    rw [loop,Dijkstra.loop]
    cases hp : st.pending with
    | nil => simp [pairs]
    | cons v vs =>
      let best := scan st.result.row vs v
      have ha : (v :: vs).argmin (fun u => (st.result.row u).cost) = some best.1 :=
        (scan_spec _ _ _).1.symm
      have hm := List.argmin_mem ha
      have hd := discard_spec best.1 (v::vs)
      have he : (discard best.1 (v::vs)).1 = st.pending.erase best.1 := by rw [hd.1,hp]
      have hl : (Dijkstra.settle g st best.1).pending.length = vs.length := by
        simp [Dijkstra.settle,hp,List.length_erase_of_mem hm]
      obtain ⟨hout,hcomp,hrem⟩ := ih (Dijkstra.settle g st best.1) (by
        rw [hl]
        simpa [hp] using hk)
      rw [hl] at hcomp hrem
      have hc : best.2 = vs.length := (scan_spec _ _ _).2
      simp only [← show best = scan st.result.row vs v from rfl,ha,he,
        advance_eq,hout,hcomp,hc,List.length_cons,pairs_succ]
      simp only [List.length_cons] at hd
      rw [pairs_succ] at hrem
      exact ⟨trivial, Nat.add_comm _ _, by omega⟩

/-- The initial deletion of the given source needs no minimum search. -/
def single (t : Table n) (s : Fin n) : Measured n :=
  let del := discard s (List.finRange n)
  let later := loop t n (first t s del.1)
  { later with removals := del.2 + later.removals }

theorem single_spec (g : Network (Fin n)) (s : Fin n) :
    let out := single (indexed g) s
    out.result = dijkstraRun g s ∧
    out.comparisons = pairs (n-1) ∧ out.removals ≤ pairs (n+1) := by
  have hp := s.isLt
  have hl : (Dijkstra.start g s).pending.length = n-1 := by
    simp [Dijkstra.start,List.length_erase_of_mem (List.mem_finRange s)]
  have hd := discard_spec s (List.finRange n)
  rw [List.length_finRange] at hd
  obtain ⟨ha,hb,hc⟩ := loop_spec g n (Dijkstra.start g s) (by omega)
  rw [hl] at hb hc
  rw [Nat.sub_add_cancel (by omega)] at hc
  simp only [single,hd.1,first_eq,pairs_succ]
  exact ⟨ha,hb,by omega⟩

/-- Counters are kept separate so each bound names the operations it covers. -/
structure Work where
  edgeVisits : Nat
  tableWrites : Nat
  probes : Nat
  comparisons : Nat
  removals : Nat
  restorations : Nat
  deriving DecidableEq, Repr

def Work.total (w : Work) : Nat :=
  w.edgeVisits + w.tableWrites + w.probes + w.comparisons + w.removals + w.restorations

/-- Queue bounds for k complete source runs. Removals include the source. -/
def Work.queue (w : Work) (k n : Nat) : Prop :=
  w.probes = k * (n*n) ∧ w.comparisons = k * pairs (n-1) ∧ w.removals ≤ k * pairs (n+1)

private theorem pairs_bound (n : Nat) : pairs (n-1) + pairs (n+1) ≤ n*n := by
  cases n with
  | zero => decide
  | succ k =>
    rw [Nat.add_sub_cancel, pairs_succ, pairs_succ]
    have h : pairs k + pairs k ≤ k * (k-1) := by unfold pairs; omega
    have hm := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

theorem Work.bound (w : Work) (k n : Nat) (h : w.queue k n) :
    w.total ≤ w.edgeVisits + w.tableWrites + k * (2 * (n*n)) + w.restorations := by
  have hm := Nat.mul_le_mul_left k (pairs_bound n)
  rw [Nat.mul_add] at hm
  rw [Work.total,Nat.two_mul,Nat.mul_add]
  unfold Work.queue at h
  omega

/-- Index the arcs once, then execute the measured list queue on this table. -/
def dijkstra (g : Network (Fin n)) (s : Fin n) : Run n × Work :=
  let tab := build g.weight g.edges
  let out := single tab.1 s
  (out.result,⟨0,tab.2,out.result.work,out.comparisons,out.removals,0⟩)

theorem dijkstra_spec (g : Network (Fin n)) (s : Fin n) :
    let out := dijkstra g s
    out.1 = dijkstraRun g s ∧ out.2.queue 1 n ∧
    out.2.tableWrites = g.edges.length ∧ out.2.edgeVisits = 0 ∧ out.2.restorations = 0 ∧
    out.2.total ≤ g.edges.length + 2 * (n*n) := by
  obtain ⟨ha,hb,hc⟩ := single_spec g s
  have hq : (dijkstra g s).2.queue 1 n := by
    simp only [dijkstra,Work.queue,ha,hb,(dijkstraRun_count g s).1,one_mul]
    exact ⟨trivial,trivial,hc⟩
  have hw := Work.bound _ _ _ hq
  refine ⟨ha,hq,build_count _ _,rfl,rfl,?_⟩
  simpa [dijkstra,build_count] using hw

/-- Correctness, path certification and the augmented work bound for the
same execution, without an externally supplied queue or adjacency invariant. -/
theorem dijkstra_correct (g : Network (Fin n)) (s : Fin n) (hn : g.model.Nonneg) :
    let out := dijkstra g s
    (∀ v, g.model.IsShortestDist s v (value out.1.row v)) ∧ check g s out.1.row ∧
    out.2.total ≤ g.edges.length + 2 * (n*n) := by
  have h := dijkstra_spec g s
  refine ⟨?_,?_,h.2.2.2.2.2⟩
  · rw [h.1]
    exact fun v => dijkstraRun_correct g s v hn
  · rw [h.1]
    exact dijkstraRun_checked g s hn

abbrev Matrix := List (List (Option Int))

/-- Keep a single copy of each source run. The potential vector and the
reweighted adjacency table are shared by every source and every column. -/
def matrix (g : Network (Fin n)) (potential : Fin n → Int) : Matrix × Work :=
  let h := Vector.ofFn potential
  let t := build (Johnson.adjust g h.get).weight g.edges
  let runs := Vector.ofFn (single t.1)
  let output := List.ofFn fun u => List.ofFn fun v =>
    (show Option Int from Johnson.restore ((runs.get u).result.row v).cost (h.get u) (h.get v))
  (output,⟨0,t.2,
    (List.ofFn fun u => (runs.get u).result.work).sum,
    (List.ofFn fun u => (runs.get u).comparisons).sum,
    (List.ofFn fun u => (runs.get u).removals).sum,
    (output.map List.length).sum⟩)

private theorem matrix_spec (g : Network (Fin n)) (h : Fin n → Int) :
    let out := matrix g h
    out.1 = (Johnson.matrix g h).1 ∧ out.2.tableWrites = g.edges.length ∧
    out.2.queue n n ∧ out.2.restorations = n*n := by
  let a := Johnson.adjust g h
  have hh : (Vector.ofFn h).get = h := funext (Vector.get_ofFn h)
  have hr (s : Fin n) :
      (single (build a.weight g.edges).1 s).result = dijkstraRun a s :=
    (single_spec a s).1
  have hc (s : Fin n) :
      (single (build a.weight g.edges).1 s).comparisons = pairs (n-1) :=
    (single_spec a s).2.1
  have hw (s : Fin n) : (dijkstraRun a s).work = n*n := (dijkstraRun_count a s).1
  have he : (List.ofFn fun s => (single (build a.weight g.edges).1 s).removals).sum ≤
      n * pairs (n+1) := by
    rw [List.sum_ofFn]
    calc
      _ ≤ ∑ _ : Fin n, pairs (n+1) := Finset.sum_le_sum fun s _ => (single_spec a s).2.2
      _ = n * pairs (n+1) := by simp
  simp only [a] at hr hc hw he
  simp only [matrix,Johnson.matrix,Johnson.rows,hh,Vector.get_ofFn,build_count,
    Work.queue,hr,hc,hw,he,List.map_ofFn,Function.comp_def,List.length_ofFn]
  simp [List.ofFn_const]

/-- Johnson reports the augmented Bellman–Ford scan even on failure.
A rejected potential never constructs an indexed table or runs a queue. -/
def johnson (g : Network (Fin n)) : Option Matrix × Work :=
  let pass := BF.run (Johnson.augment g) (Johnson.vertices n) none
  match pass.1 with
  | none => (none,⟨pass.2,0,0,0,0,0⟩)
  | some p =>
    let out := matrix g (Johnson.potential p)
    (some out.1,{out.2 with edgeVisits := pass.2})

theorem johnson_spec (g : Network (Fin n)) :
    let out := johnson g
    out.1 = (johnsonRun g).1 ∧
    out.2.edgeVisits = (n+1) * (n + g.edges.length) ∧
    (match out.1 with
      | none => out.2 = ⟨(n+1) * (n + g.edges.length),0,0,0,0,0⟩
      | some _ => out.2.tableWrites = g.edges.length ∧ out.2.queue n n ∧
          out.2.restorations = n*n) := by
  have hb : (BF.run (Johnson.augment g) (Johnson.vertices n) none).2 =
      (n+1) * (n + g.edges.length) := by
    rw [BF.run_count _ _ _ (by simp [Johnson.vertices])]
    simp [Johnson.vertices,Johnson.augment]
  cases hp : (BF.run (Johnson.augment g) (Johnson.vertices n) none).1 with
  | none => simp [johnson,johnsonRun,hp,hb]
  | some p =>
    obtain ⟨ha,ht,hq,hr⟩ := matrix_spec g (Johnson.potential p)
    simp only [johnson,johnsonRun,hp,hb]
    exact ⟨congrArg some ha,trivial,ht,hq,hr⟩

/-- The original counter can be reported without running either solver again. -/
theorem johnson_projection (g : Network (Fin n)) :
    let out := johnson g
    (out.1,out.2.edgeVisits + out.2.probes) = johnsonRun g := by
  obtain ⟨ho,hb,hcase⟩ := johnson_spec g
  refine Prod.ext ho ?_
  dsimp only
  rw [johnsonRun_count,← ho,hb]
  cases hh : (johnson g).1 with
  | none =>
    rw [hh] at hcase
    simp [hcase]
  | some m =>
    rw [hh] at hcase
    simp [hcase.2.1.1]

/-- The same returned option carries the graph specification and determines
whether the cost includes reweighting, all n queues and output restoration. -/
theorem johnson_correct (g : Network (Fin n)) :
    let out := johnson g
    (out.1 = none ↔ ¬g.model.NoNegCycle) ∧
    (∀ m, out.1 = some m → Johnson.Valid g m) ∧
    out.2.total ≤ (n+1) * (n + g.edges.length) +
      if out.1.isSome then g.edges.length + n * (2 * (n*n)) + n*n else 0 := by
  obtain ⟨ho,hb,hcase⟩ := johnson_spec g
  refine ⟨by rw [ho]; exact (johnsonRun_correct g).1,
    by rw [ho]; exact (johnsonRun_correct g).2,?_⟩
  cases hh : (johnson g).1 with
  | none =>
    rw [hh] at hcase
    simp [hcase,Work.total]
  | some m =>
    rw [hh] at hcase
    obtain ⟨ht,hq,hr⟩ := hcase
    have h := Work.bound _ _ _ hq
    rw [hb,ht,hr] at h
    simpa [Nat.add_assoc] using h

end CLRS.Experiments.Graph.Dense
