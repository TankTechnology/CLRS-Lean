import CLRSLean.Experiments.Flow.Slack

/-!
# Partner probes and alternating-path edits

A phase searches one fixed list of matching edges in both directions.
Each probe tests one endpoint and stops on success. The path returned by
the measured walk is the path used by the chapter augmentation theorem.
Each edit inserts or erases one edge.
-/

namespace CLRS.Experiments.Assignment

open Chapter26 Matchings AssignmentProblem AssignmentProblem.Problem Finset

variable {V : Type} [Fintype V] [LinearOrder V]
variable {P : Input V} {y : V → ℤ} {M : Matching V P.G}

/-- A fixed traversal order for the matching throughout one phase. -/
structure Partners (M : Matching V P.G) where
  edges : List (V × V)
  mem : ∀ e, e ∈ edges ↔ e ∈ M.edges
  bound : edges.length ≤ P.G.R.card

/-- Enumerate the matching once, in increasing lexicographic order. -/
def partners (M : Matching V P.G) : Partners (P := P) M := by
  refine ⟨((M.edges.image toLex).sort (· ≤ ·)).map ofLex,?_,?_⟩
  · rintro ⟨l,r⟩
    simp
  · have h : M.matchedLeft ⊆ P.G.L := by
      intro l hl
      obtain ⟨r,hr⟩ := (M.mem_matchedLeft_iff l).mp hl
      exact M.left_mem_L hr
    have hh := card_le_card h
    rw [M.matchedLeft_card] at hh
    rw [← P.balanced]
    simp [card_image_of_injective _ toLex.injective]
    exact hh

/-- A scan checks one endpoint of each visited edge, up to the first match. -/
def probe (side : V × V → V) (v : V) : List (V × V) → Option (V × V) × ℕ
  | [] => (none,0)
  | e :: es => if side e = v then (some e,1) else
      let tail := probe side v es
      (tail.1,tail.2 + 1)

omit [Fintype V] in
/-- Successful scans stop on a matching edge. A failed scan exhausts the list. -/
theorem probe_spec (side : V × V → V) (v : V) (es : List (V × V)) :
    let q := probe side v es
    q.2 ≤ es.length ∧
    (∀ e, q.1 = some e → e ∈ es ∧ side e = v) ∧
    (q.1 = none → q.2 = es.length ∧ ∀ e ∈ es, side e ≠ v) := by
  induction es with
  | nil => simp [probe]
  | cons a es ih =>
    rw [probe]
    split
    · simp_all
    · dsimp only at ih ⊢
      refine ⟨Nat.succ_le_succ ih.1,fun e he => ?_,fun hn => ?_⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 e he).1,(ih.2.1 e he).2⟩
      · obtain ⟨hlen,hmiss⟩ := ih.2.2 hn
        simp_all

/-- A partner from the measured lookup can replace the chapter choice. -/
theorem update_with_partner {t : Tree P y M} {es : Table V} (h : Valid t es)
    (δ : ℤ) (l r : V) (hl : l ∈ t.S) (hr : r ∈ P.G.R) (hout : r ∉ t.T)
    (ht : P.model.Tight (labels (shift y δ t.S t.T)) l r) (u : V) (hu : (u,r) ∈ M.edges) :
    Valid (growWith (changeTree t δ) l r hl hr hout ht u hu)
      (update P (shift y δ t.S t.T) δ u r es) := by
  have hm := (M.mem_matchedRight_iff r).mpr ⟨u,hu⟩
  have he : u = partner (P := P) M hm :=
    M.h_unique_right _ _ _ hu (matchedPartner_mem (P := P.model) M hm)
  simpa only [grow,he] using update_valid h δ l r hl hr hout ht hm

/-- Query the edge list in the other direction along an alternating path. -/
def findColumn (ps : Partners (P := P) M) (l : V) (hl : l ∈ M.matchedLeft) :
    { z : V × ℕ // z.1 = column (P := P) M hl ∧ z.2 ≤ P.G.R.card } := by
  have h := probe_spec Prod.fst l ps.edges
  have edge : (l,column (P := P) M hl) ∈ M.edges :=
    leftPartner_mem (P := P.model) M hl
  let q := probe Prod.fst l ps.edges
  match hq : q.1 with
  | none => exact False.elim ((h.2.2 hq).2 _ ((ps.mem _).mpr edge) rfl)
  | some e =>
    have he := h.2.1 e hq
    have hr : (l,e.2) ∈ M.edges := by rw [← he.2]; exact (ps.mem _).mp he.1
    exact ⟨(e.2,q.2),M.h_unique_left _ _ _ hr edge,h.1.trans ps.bound⟩

/-- Follow parent links, charging exactly the endpoint tests of reverse lookups. -/
def walk (ps : Partners (P := P) M) (t : Tree P y M) :
    (k : ℕ) → (l : V) → (hl : l ∈ t.S) → (h : t.rank l ≤ k) →
      { z : List V × ℕ // z.1 = back t k l hl h ∧ z.2 ≤ z.1.length / 2 * P.G.R.card }
  | 0, l, hl, h => ⟨([t.u],0),by rw [back],Nat.zero_le _⟩
  | k+1, l, hl, h => by
    if hu : l = t.u then
      exact ⟨([t.u],0),by rw [back,dif_pos hu],Nat.zero_le _⟩
    else
      let q := findColumn (P := P) ps l (t.hleft_matched l hl hu)
      let r := q.val.1
      have he : (l,r) ∈ M.edges := by
        rw [show r = _ from q.property.1]
        exact leftPartner_mem (P := P.model) M (t.hleft_matched l hl hu)
      have hr := t.hpartner_in_T l hl hu r he
      let tail := walk ps t k (t.treeParent r) (t.htree_parent_mem r hr)
        (by have := t.hrank_lt r hr; have := t.hrank_match r hr l he; omega)
      refine ⟨(tail.val.1 ++ [r,l],tail.val.2 + q.val.2),?_,?_⟩
      · dsimp only
        rw [tail.property.1,back_eq,back,dif_neg hu]
        dsimp only
        rw [back_eq]
        simp only [r,q.property.1]
      · dsimp only
        rw [List.length_append,show [r,l].length = 2 from rfl,
          show (tail.val.1.length + 2) / 2 = tail.val.1.length / 2 + 1 by omega, Nat.succ_mul]
        exact Nat.add_le_add tail.property.2 q.property.2

/-- Execute path updates, counting the final insertion and each preceding swap. -/
def patch (E : Finset (V × V)) : List V → Finset (V × V) × ℕ
  | [l,r] => (insert (l,r) E,1)
  | l :: r :: l' :: rest =>
      let tail := patch (insert (l,r) (E.erase (l',r))) (l' :: rest)
      (tail.1,tail.2 + 2)
  | _ => (E,0)

omit [Fintype V] in
/-- The edit count is exactly the number of edges along the supplied path. -/
theorem patch_spec (E : Finset (V × V)) (p : List V) :
    (patch E p).1 = edit E p ∧ (patch E p).2 = p.length - 1 := by
  induction E,p using edit.induct with
  | case1 => simp [patch,edit]
  | case2 E l r l' rest ih => simp [patch,edit,ih]
  | case3 p E h₁ h₂ =>
    match p with
    | [] | [_] => simp [edit,patch]
    | [_,_] => exact False.elim (h₁ _ _ rfl)
    | _ :: _ :: _ :: _ => exact False.elim (h₂ _ _ _ _ rfl)

/-- One augmentation, with counts for the terminal walk and for the path edits. -/
structure Augmentation (P : Input V) (y : V → ℤ) (M : Matching V P.G) where
  result : Matching V P.G
  probes : ℕ
  edits : ℕ
  size_eq : result.size = M.size + 1
  tight : P.model.IsTightMatching (labels y) result
  probes_le : probes ≤ P.G.R.card * P.G.R.card
  edits_le : edits ≤ 2 * P.G.R.card

/-- The measured walk and edits implement the same augmentation as the original solver. -/
def augmentMeasured (ps : Partners (P := P) M) (t : Tree P y M)
    (l r : V) (hl : l ∈ t.S) (hr : r ∈ P.G.R) (hout : r ∉ t.T)
    (ht : P.model.Tight (labels y) l r) (free : M.IsUnmatchedRight r)
    (tight : P.model.IsTightMatching (labels y) M) : Augmentation P y M := by
  let route := walk ps t (t.rank l) l hl le_rfl
  let p := route.val.1 ++ [r]
  let res := patch M.edges p
  let out := augment t l r hl hr hout ht free tight
  have heq : res.1 = out.val.edges := by
    rw [show res.1 = _ from (patch_spec M.edges p).1]
    unfold p
    rw [route.property.1]
    rfl
  have ok : Bipartite.Valid P.G res.1 := by
    rw [heq]
    exact ⟨out.val.h_subset,out.val.h_unique_left,out.val.h_unique_right⟩
  have len : p.length ≤ 2 * P.G.R.card := by
    have hp := augmentingPath_isAugmenting t hl hr hout free ht
    have h := card_union_add_card_inter P.G.L P.G.R
    rw [P.G.h_cover,P.G.h_disjoint,card_empty,card_univ,P.balanced] at h
    have he : p = augmentingPath t hl (r := r) := by
      unfold p
      rw [route.property.1,back_eq]
      rfl
    rw [he]
    exact hp.nodup.length_le_card.trans (by omega)
  refine ⟨⟨res.1,ok.1,ok.2.1,ok.2.2⟩,route.val.2,res.2,?_,?_,?_,?_⟩
  · change res.1.card = _
    rw [heq]
    exact out.property.1
  · intro e he
    exact out.property.2 e (heq ▸ (show e ∈ res.1 from he))
  · refine route.property.2.trans (Nat.mul_le_mul_right _ ?_)
    simp only [p,List.length_append,List.length_singleton] at len
    omega
  · rw [show res.2 = _ from (patch_spec M.edges p).2]
    omega

/-- Counts on the executed branches. Labels count the target sets of functional shifts. -/
structure Charges where
  seeded : ℕ := 0
  filtered : ℕ := 0
  refreshed : ℕ := 0
  labels : ℕ := 0
  probes : ℕ := 0
  reverseProbes : ℕ := 0
  edits : ℕ := 0
  deriving Repr, DecidableEq

/-- Sum counts componentwise across pivots or phases. -/
def Charges.add (a b : Charges) : Charges :=
  ⟨a.seeded + b.seeded, a.filtered + b.filtered, a.refreshed + b.refreshed,
   a.labels + b.labels, a.probes + b.probes, a.reverseProbes + b.reverseProbes, a.edits + b.edits⟩

/-- Additional operations tracked alongside the minimum-slack scans. -/
def Charges.total (c : Charges) : ℕ :=
  c.seeded + c.filtered + c.refreshed + c.labels + c.probes + c.reverseProbes + c.edits

/-- Each component is charged once in the combined count. -/
theorem Charges.total_add (a b : Charges) :
    (a.add b).total = a.total + b.total := by
  unfold Charges.total Charges.add
  dsimp only
  omega

/-- Each row or column addressed by the label update is a vertex of its part. -/
theorem label_bound (t : Tree P y M) :
    t.S.card + t.T.card ≤ 2 * P.G.R.card := by
  have hs : t.S.card ≤ P.G.L.card := card_le_card t.hS_subset
  have ht : t.T.card ≤ P.G.R.card := card_le_card t.hT_subset
  rw [P.balanced] at hs
  omega

/-- A pivot filters and refreshes at most one cell per column, touches at
most two labels per column and tests at most one endpoint per matched edge.
Only the final pivot walks the path and edits the matching. -/
def phaseBudget (n fuel : ℕ) := fuel * (5 * n) + n * n + 2 * n

end CLRS.Experiments.Assignment
