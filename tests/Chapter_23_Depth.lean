import CLRSLean.FourthEdition.Chapter_23
import CLRSLean.FourthEdition.Chapter_22.Section_22_4_Difference_Constraints

open CLRS.Chapter24 WeightedGraph

private def edge : WeightedGraph (Fin 2) where
  edges := {(0,1)}
  w := fun _ _ => -3

private theorem noCycle : edge.NoNegCycle := by
  intro a p hp
  have h := edge.le_add_walkWeight_of_potential (fun i => if i = 0 then 0 else -3)
    (by intro i j he; simp [edge] at he; obtain ⟨rfl,rfl⟩ := he; norm_num [edge]) a a p hp
  linarith

-- With just two vertices every intermediate vertex is an endpoint.
private theorem pred01 : edge.floydWarshallPi 0 1 = some 0 := by
  unfold floydWarshallPi
  generalize (Finset.univ : Finset (Fin 2)).toList = ks
  induction ks with
  | nil => simp [edge, Adj]
  | cons k ks ih =>
    rw [Pi_cons]
    fin_cases k <;> simp [edge.D_diag_eq_zero noCycle, ih]

example : reconstructPathFuel edge.floydWarshallPi 1 0 1 = [] ∧
    reconstructPathFuel edge.floydWarshallPi 2 0 1 = [0,1] ∧ edge.floydWarshall 0 1 = -3 := by
  have h2 : reconstructPathFuel edge.floydWarshallPi 2 0 1 = [0,1] := by
    simp [reconstructPathFuel, pred01]
  refine ⟨by simp [reconstructPathFuel, pred01], h2, ?_⟩
  have h := CLRS.Chapter24.WeightedGraph.reconstructPathFuel_weight_eq edge noCycle 2 0 1
    (by simp [h2])
  rw [← h, h2]
  norm_num [edge, walkWeight]

private def chain : WeightedGraph (Fin 3) where
  edges := {(0,1),(1,2)}
  w := fun _ _ => -3

private theorem chainPot (b : ℝ) (hb : 3 ≤ b) (i j : Fin 3) (h : (i,j) ∈ chain.edges) :
    -b * (j.val : ℝ) ≤ -b * (i.val : ℝ) + chain.w i j := by
  simp [chain] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [chain] <;> linarith

private theorem chainNC : chain.NoNegCycle := by
  intro i p hp
  have h := chain.le_add_walkWeight_of_potential _ (chainPot 3 le_rfl) i i p hp
  linarith

example : chain.transitiveClosure 0 2 = true ∧ chain.transitiveClosure 2 0 = false ∧
    chain.transitiveClosure 2 2 = true := by
  rw [← Bool.not_eq_true]
  simp only [CLRS.Chapter24.WeightedGraph.transitiveClosure_iff_exists_walk chain chainNC]
  refine ⟨⟨[0,1,2], ⟨by simp [chain, Adj],rfl,rfl⟩⟩, ?_, ⟨[2], ⟨by simp,rfl,rfl⟩⟩⟩
  rintro ⟨p,hp⟩
  let b := |walkWeight chain.w p| + 3
  have hb : 3 ≤ b := le_add_of_nonneg_left (abs_nonneg _)
  have h := chain.le_add_walkWeight_of_potential _ (chainPot b hb) 2 0 p hp
  norm_num [b] at h
  linarith [le_abs_self (walkWeight chain.w p), abs_nonneg (walkWeight chain.w p)]

private def rows : edge.SparseRows := ⟨#v[[1],[]], by decide, by decide⟩

example : ∃ result, (edge.sparseJohnson rows).1 = some result ∧
    result[0][1] = -3 ∧ result[1][0] = ⊤ := by
  obtain ⟨result, hr, _⟩ := edge.sparseJohnson_read rows noCycle
  have h := (CLRS.Chapter24.WeightedGraph.sparseJohnson_success_spec edge rows hr).2
  refine ⟨result, hr, ?_, ?_⟩
  · have hu := (h 0 1).1 [0,1] ⟨by simp [edge, Adj],rfl,rfl⟩
    have hle (p : List (Fin 2)) (hp : edge.IsWalkFrom 0 1 p) : (-3 : ℝ) ≤ walkWeight edge.w p := by
      have hl := edge.le_add_walkWeight_of_potential (fun i => if i = 0 then 0 else -3)
        (by intro i j he; simp [edge] at he; obtain ⟨rfl,rfl⟩ := he; norm_num [edge]) 0 1 p hp
      simpa using hl
    refine le_antisymm (by simpa [walkWeight, edge] using hu) ?_
    rcases (h 0 1).2 with he | ⟨p,hp,he⟩
    · exact le_top.trans_eq he.symm
    · exact le_trans (by simpa using (WithTop.coe_le_coe.mpr (hle p hp))) he.le
  · rcases (h 1 0).2 with he | ⟨p,hp,he⟩
    · exact he
    cases p with
    | nil => simpa using hp.head
    | cons i t =>
      have hi : i = 1 := by simpa using hp.head
      subst i
      cases t with
      | nil => simpa using hp.last
      | cons j t => have hbad := hp.chain.rel_head; simp [edge, Adj] at hbad

private def loop : WeightedGraph (Fin 2) := ⟨{(1,1)}, fun _ _ => -3⟩
private def loopRows : loop.SparseRows := ⟨#v[[],[1]], by decide, by decide⟩

example : (loop.sparseJohnson loopRows).1 = none ∧
    (loop.sparseJohnson loopRows).2 ≤ sparseJohnsonBudget 2 1 ∧
    (edge.sparseJohnson rows).2 ≤ sparseJohnsonBudget 2 1 := by
  refine ⟨(loop.sparseJohnson_eq_none_iff loopRows).mpr ?_,
    CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_le loop loopRows,
    CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_le edge rows⟩
  intro h
  have hb := h 1 [1,1] ⟨by simp [loop, Adj],rfl,rfl⟩
  norm_num [loop, walkWeight] at hb

example (G : WeightedGraph (Fin 0)) (r : G.SparseRows) : (G.sparseJohnson r).2 = 0 := by
  have he : G.edges = ∅ := by ext p; exact Fin.elim0 p.1
  have h := CLRS.Chapter24.WeightedGraph.sparseJohnson_cost_le G r
  rw [he] at h
  exact Nat.eq_zero_of_le_zero h

-- Add a third, isolated vertex. The fresh source still reaches it.
private def isolated : WeightedGraph (Fin 3) := ⟨{(0,1)}, fun _ _ => -3⟩
private def f (i : Fin 3) : ℝ := if i = 1 then -3 else 0
private theorem isoNC : isolated.NoNegCycle := by
  intro i p hp
  have h := isolated.le_add_walkWeight_of_potential f
    (by intro i j he; simp [isolated] at he; obtain ⟨rfl,rfl⟩ := he; norm_num [isolated,f]) i i p hp
  linarith

private theorem lower (v : Fin 3) : f v ≤ isolated.johnsonPotential isoNC v := by
  let q : Option (Fin 3) → ℝ := fun a => (a.map f).getD 0
  have feasible : ∀ i j, (i,j) ∈ isolated.johnsonAugmentedGraph.edges →
      q j ≤ q i + isolated.johnsonAugmentedGraph.w i j := by
    intro i j
    cases i <;> cases j <;> simp [q, johnsonAugmentedGraph, isolated, f]
    all_goals split_ifs <;> norm_num <;> intros <;> subst_vars <;> simp_all
  rcases (isolated.johnsonPotential_isShortestDist isoNC v).2 with ht | ⟨p,hp,he⟩
  · simp at ht
  have h := isolated.johnsonAugmentedGraph.le_add_walkWeight_of_potential q feasible _ _ p hp
  rw [← WithTop.coe_injective he]
  simpa [q] using h

private theorem upper (v : Fin 3) : isolated.johnsonPotential isoNC v ≤ 0 := by
  have h := (isolated.johnsonPotential_isShortestDist isoNC v).1 [none,some v]
    ⟨by simp [Adj, johnsonAugmentedGraph],rfl,rfl⟩
  simpa [johnsonAugmentedGraph, walkWeight] using h

example : isolated.johnsonPotential isoNC 0 = 0 ∧ isolated.johnsonPotential isoNC 1 = -3 ∧
    isolated.johnsonPotential isoNC 2 = 0 ∧
    isolated.reweightedWeight (isolated.johnsonPotential isoNC) 0 1 = 0 := by
  have h0 := (upper 0).antisymm (by simpa [f] using lower 0)
  have h2 := (upper 2).antisymm (by simpa [f,show (2 : Fin 3) ≠ 1 by decide] using lower 2)
  have ht := CLRS.Chapter24.WeightedGraph.johnsonPotential_triangle isolated isoNC 0 1 (by decide)
  have h1 : isolated.johnsonPotential isoNC 1 ≤ -3 := ht.trans (by rw [h0]; norm_num [isolated])
  have he : isolated.johnsonPotential isoNC 1 = -3 := le_antisymm h1 (by simpa [f] using lower 1)
  exact ⟨h0,he,h2,by rw [reweightedWeight_eq,h0,he]; norm_num [isolated]⟩
