import CLRSLean.FourthEdition.Chapter_23.Section_23_2_Floyd_Warshall
import CLRSLean.FourthEdition.Chapter_22.Section_22_2_SSSP_In_DAGs

/-!
# 23.2. Completeness of Floyd–Warshall predecessor reconstruction

Zero-weight cycles rule out a strict decrease in distance at every predecessor
lookup. Instead we track which intermediate entries are tight for a feasible
potential. A tight entry never changes again, including its predecessor.
A newly tight entry inherits a predecessor chain from the pivot row until it
meets an already tight entry. This gives induction along the actual pointers
without changing the algorithm's tie policy.

A finite set of vertices encountered along that induction bounds the number
of lookups. In particular, the original vertex-count fuel suffices.
-/

namespace CLRS.Chapter24.WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)

/-- The row from {lit}`a` to {lit}`v` attains the potential difference. -/
private def tight (d : V → WithTop ℝ) (ks : List V) (a v : V) : Prop :=
  d v ≠ ⊤ ∧ d a + G.D ks a v = d v

private theorem tight_induction (d : V → WithTop ℝ)
    (hd : ∀ a v, G.Adj a v → d v ≤ d a + (G.w a v : WithTop ℝ))
    (ks : List V) (a : V) (P : V → Prop) (ha : P a)
    (step : ∀ x y, G.tight d ks a x → G.tight d ks a y →
      G.Pi ks a y = some x → P x → P y)
    (j : V) (hj : G.tight d ks a j) : P j := by
  have lower (l : List V) (x y : V) : d y ≤ d x + G.D l x y := by
    rcases G.D_attainable l x y with he | ⟨p, hp, he⟩
    · simp [he]
    rw [← he]
    exact G.le_add_walkWeight_of_respects hd p x y hp
  induction ks generalizing a j P with
  | nil =>
    by_cases h : a = j
    · exact h ▸ ha
    have he : G.Adj a j := by
      by_contra hn
      exact hj.1 (by simpa [weightMatrix, h, hn] using hj.2.symm)
    have hfin : d a ≠ ⊤ :=
      (WithTop.add_ne_top.mp (hj.2 ▸ hj.1 : d a + G.D [] a j ≠ ⊤)).1
    exact step a j ⟨hfin, by simp [weightMatrix]⟩ hj (by simp [h, he]) ha
  | cons k ks ih =>
    have keep (x : V) (hx : G.tight d ks a x) :
        G.tight d (k :: ks) a x ∧ G.Pi (k :: ks) a x = G.Pi ks a x := by
      have hfin : d a ≠ ⊤ :=
        (WithTop.add_ne_top.mp (hx.2 ▸ hx.1 : d a + G.D ks a x ≠ ⊤)).1
      have hn : ¬ G.D ks a k + G.D ks k x < G.D ks a x := by
        intro h
        have hb := lower (k :: ks) a x
        rw [D_cons, min_eq_right h.le, ← hx.2] at hb
        exact (WithTop.add_lt_add_left hfin h).not_ge hb
      exact ⟨⟨hx.1, by rw [D_cons, min_eq_left (le_of_not_gt hn), hx.2]⟩,
        G.Pi_cons_not_lt hn⟩
    have old (x : V) (hx : G.tight d ks a x) : P x := by
      refine ih a P ha ?_ x hx
      intro u v hu hv hp
      exact step u v (keep u hu).1 (keep v hv).1 ((keep v hv).2.trans hp)
    by_cases ht : G.tight d ks a j
    · exact old j ht
    have he : d a + (G.D ks a k + G.D ks k j) = d j := by
      have hh := hj.2
      rw [D_cons] at hh
      rcases le_total (G.D ks a j) (G.D ks a k + G.D ks k j) with h | h
      · rw [min_eq_left h] at hh
        exact (ht ⟨hj.1, hh⟩).elim
      rw [min_eq_right h] at hh
      exact hh
    rw [← add_assoc] at he
    have hfin := WithTop.add_ne_top.mp (he ▸ hj.1 :
      d a + G.D ks a k + G.D ks k j ≠ ⊤)
    have htk : G.tight d ks a k := by
      have hh : d a + G.D ks a k = d k := by
        refine le_antisymm (le_of_not_gt ?_) (lower ks a k)
        intro hlt
        exact (WithTop.add_lt_add_right hfin.2 hlt).not_ge
          (he.le.trans (lower ks k j))
      exact ⟨hh ▸ hfin.1, hh⟩
    rw [htk.2] at he
    have via (x : V) (hx : G.tight d ks k x) : G.tight d (k :: ks) a x := by
      refine ⟨hx.1, le_antisymm ?_ (lower _ _ _)⟩
      rw [D_cons]
      exact (add_le_add_right (min_le_right _ _) (d a)).trans_eq
        (by rw [← add_assoc, htk.2, hx.2])
    refine ih k P (old k htk) ?_ j ⟨hj.1, he⟩
    intro x y hx hy hp px
    by_cases hold : G.tight d ks a y
    · exact old y hold
    have improve : G.D ks a k + G.D ks k y < G.D ks a y := by
      by_contra! h
      refine hold ⟨hy.1, le_antisymm ?_ (lower ks a y)⟩
      exact (add_le_add_right h (d a)).trans_eq (by rw [← add_assoc, htk.2, hy.2])
    exact step x y (via x hx) (via y hy) ((G.Pi_cons_lt improve).trans hp) px

/-- The set records a fuel bound for all previously visited vertices. Revisiting
an old vertex costs no extra fuel in this argument. -/
private def bounded (pred : V → V → Option V) (s j : V) : Prop :=
  ∃ seen : Finset V, j ∈ seen ∧ ∀ x ∈ seen, ∀ n, seen.card ≤ n →
    reconstructPathFuel pred n s x ≠ []

private theorem bounded_step (pred : V → V → Option V) (s x y : V)
    (h : pred s y = some x) (hx : bounded pred s x) : bounded pred s y := by
  obtain ⟨seen, he, hb⟩ := hx
  by_cases hy : y ∈ seen
  · exact ⟨seen, hy, hb⟩
  refine ⟨insert y seen, Finset.mem_insert_self _ _, ?_⟩
  intro z hz n hn
  rw [Finset.card_insert_of_notMem hy] at hn
  rcases Finset.mem_insert.mp hz with rfl | hz
  · cases n with
    | zero => omega
    | succ n =>
      by_cases hs : s = z
      · rw [reconstructPathFuel_ne_nil _ _ _ _ (by omega) hs]
        simp
      rw [reconstructPathFuel_cons pred n s z x h hs (hb x he n (by omega))]
      simp
  exact hb z hz n (by omega)

/-- With no negative cycles, following the computed predecessor table at
vertex-count fuel succeeds exactly on reachable pairs. -/
theorem fwReconstructPath_complete (hNC : G.NoNegCycle) (i j : V) :
    G.fwReconstructPath i j ≠ [] ↔ ∃ p, G.IsWalkFrom i j p := by
  constructor
  · exact fun h => ⟨_, G.reconstructPathFuel_isWalkFrom _ _ i j G.floydWarshallPi_adj h⟩
  rintro ⟨p, hp⟩
  have hd (x y : V) (he : G.Adj x y) :
      G.floydWarshall i y ≤ G.floydWarshall i x + (G.w x y : WithTop ℝ) :=
    G.isShortestDist_edge_ineq i x y _ (G.floydWarshall_isShortestDist hNC i) he
  have hj : G.tight (G.floydWarshall i) Finset.univ.toList i j :=
    ⟨ne_top_of_le_ne_top WithTop.coe_ne_top (G.floydWarshall_le_walk hNC i j p hp),
      by simp only [floydWarshall, G.D_diag_eq_zero hNC, zero_add]⟩
  have hi : bounded G.floydWarshallPi i i := by
    refine ⟨{i}, by simp, ?_⟩
    intro x hx n hn
    rw [Finset.card_singleton] at hn
    rw [reconstructPathFuel_ne_nil _ _ _ _ hn (Finset.mem_singleton.mp hx).symm]
    simp
  obtain ⟨seen, hmem, hb⟩ := G.tight_induction _ hd _ i _ hi
    (fun x y _ _ => bounded_step _ i x y) j hj
  exact hb j hmem _ (Finset.card_le_univ seen)

/-- Reconstruction returns an actual shortest walk, with the advertised
endpoints and stored weight, on every reachable input. -/
theorem fwReconstructPath_spec (hNC : G.NoNegCycle) (i j : V)
    (hr : ∃ p, G.IsWalkFrom i j p) :
    G.IsWalkFrom i j (G.fwReconstructPath i j) ∧
    (walkWeight G.w (G.fwReconstructPath i j) : WithTop ℝ) = G.floydWarshall i j := by
  have h := (G.fwReconstructPath_complete hNC i j).mpr hr
  exact ⟨G.reconstructPathFuel_isWalkFrom _ _ i j G.floydWarshallPi_adj h,
    G.reconstructPathFuel_weight_eq hNC _ i j h⟩

end CLRS.Chapter24.WeightedGraph
