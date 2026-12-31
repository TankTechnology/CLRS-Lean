import CLRSLean.Experiments.Flow.Assignment

/-!
# Computing tree updates under the chapter invariant

All run-time fields of the Hungarian tree are finite sets, parents and
ranks. Real-valued labels occur exclusively in erased proofs. Partner
queries on a finite matching have a unique answer. The updates below are
linked to the chapter's tree and matching operations, including path swaps.
-/

namespace CLRS.Experiments.Assignment

open Chapter26 Matchings AssignmentProblem AssignmentProblem.Problem Finset

variable {V : Type} [Fintype V] [LinearOrder V]
variable {P : Input V} {y : V → ℤ} {M : Matching V P.G}

abbrev Tree (P : Input V) (y : V → ℤ) (M : Matching V P.G) :=
  P.model.HungarianTree (labels y) M

def first (u : V) (hu : u ∈ P.G.L) (free : M.IsUnmatchedLeft u) : Tree P y M := by
  refine ⟨u,{u},∅,?_,?_,?_,?_,?_,?_,?_,?_,
    fun _ => u,?_,?_,?_,fun v => if v = u then 0 else 1,?_,?_,?_⟩
  all_goals let init := initialTree (P := P.model) (y := labels y) u hu free
  · exact init.hS_subset
  · exact init.hT_subset
  · exact init.hu_mem
  · exact init.hu_free
  · exact init.hT_matched
  · exact init.hpartner_in_S
  · exact init.hleft_matched
  · exact init.hpartner_in_T
  · exact init.htree_parent_mem
  · exact init.htree_tight
  · exact init.htree_not_matching
  · exact init.hrank_u
  · exact init.hrank_lt
  · exact init.hrank_match

def partner (M : Matching V P.G) {r : V} (h : r ∈ M.matchedRight) : V :=
  Fintype.choose (fun l => (l,r) ∈ M.edges) (by
    obtain ⟨l,hl⟩ := (M.mem_matchedRight_iff r).mp h
    exact ⟨l,hl,fun l' hl' => M.h_unique_right l' l r hl' hl⟩)

def column (M : Matching V P.G) {l : V} (h : l ∈ M.matchedLeft) : V :=
  Fintype.choose (fun r => (l,r) ∈ M.edges) (by
    obtain ⟨r,hr⟩ := (M.mem_matchedLeft_iff l).mp h
    exact ⟨r,hr,fun r' hr' => M.h_unique_left l r' r hr' hr⟩)

/-- Use the row returned by a matching lookup directly in the tree and rank updates. -/
def growWith (t : Tree P y M) (l r : V) (hl : l ∈ t.S) (hr : r ∈ P.G.R)
    (hout : r ∉ t.T) (ht : P.model.Tight (labels y) l r) (u : V) (hu : (u,r) ∈ M.edges) :
    Tree P y M := by
  have hm := (M.mem_matchedRight_iff r).mpr ⟨u,hu⟩
  have he : u = matchedPartner (P := P.model) M hm :=
    M.h_unique_right _ _ _ hu (matchedPartner_mem (P := P.model) M hm)
  refine ⟨t.u,insert u t.S,insert r t.T,?_,?_,?_,?_,?_,?_,?_,?_,
    fun v => if v = r then l else t.treeParent v,?_,?_,?_,fun v => if v = u ∨ v = r then t.rank l + 1 else t.rank v,?_,?_,?_⟩
  all_goals
    let next := growTree t l r hl hr hout ht hm
    try rw [he]
  · exact next.hS_subset
  · exact next.hT_subset
  · exact next.hu_mem
  · exact next.hu_free
  · exact next.hT_matched
  · exact next.hpartner_in_S
  · exact next.hleft_matched
  · exact next.hpartner_in_T
  · exact next.htree_parent_mem
  · exact next.htree_tight
  · exact next.htree_not_matching
  · exact next.hrank_u
  · exact next.hrank_lt
  · exact next.hrank_match

/-- Grow the tree using the unique partner of the matched column. -/
def grow (t : Tree P y M) (l r : V) (hl : l ∈ t.S) (hr : r ∈ P.G.R)
    (hout : r ∉ t.T) (ht : P.model.Tight (labels y) l r) (hm : r ∈ M.matchedRight) :
    Tree P y M :=
  growWith t l r hl hr hout ht (partner (P := P) M hm) (matchedPartner_mem (P := P.model) M hm)

def shift (y : V → ℤ) (δ : ℤ) (S T : Finset V) (v : V) :=
  if v ∈ S then y v + δ else if v ∈ T then y v - δ else y v

theorem shifted (P : Input V) (y : V → ℤ) (δ : ℤ) (S T : Finset V) :
    labels (shift y δ S T) = P.model.adjustPotential (labels y) δ S T := by
  ext v
  simp [labels,shift,adjustPotential,Int.cast_ite]

def changeTree (t : Tree P y M) (δ : ℤ) : Tree P (shift y δ t.S t.T) M :=
  ⟨t.u,t.S,t.T,t.hS_subset,t.hT_subset,t.hu_mem,t.hu_free,t.hT_matched,
    t.hpartner_in_S,t.hleft_matched,t.hpartner_in_T,t.treeParent,t.htree_parent_mem,
    by rw [shifted P]; exact (adjustTree t δ).htree_tight,
    t.htree_not_matching,t.rank,t.hrank_u,t.hrank_lt,t.hrank_match⟩

def back (t : Tree P y M) : (k : ℕ) → (l : V) → l ∈ t.S → t.rank l ≤ k → List V
  | 0, l, hl, _ => [t.u]
  | k+1, l, hl, h =>
    if hu : l = t.u then [t.u] else
      let r := column (P := P) M (t.hleft_matched l hl hu)
      have he : (l,r) ∈ M.edges := leftPartner_mem (P := P.model) M (t.hleft_matched l hl hu)
      have hr := t.hpartner_in_T l hl hu r he
      back t k (t.treeParent r) (t.htree_parent_mem r hr)
        (by have := t.hrank_lt r hr; have := t.hrank_match r hr l he; omega) ++ [r,l]

theorem back_eq (t : Tree P y M) (k : ℕ) (l : V) (hl : l ∈ t.S) (h : t.rank l ≤ k) :
    back t k l hl h = pathToLeft t l hl := by
  induction k generalizing l with
  | zero =>
    have hu : l = t.u := by
      by_contra ne
      let r := column (P := P) M (t.hleft_matched l hl ne)
      have he : (l,r) ∈ M.edges := leftPartner_mem (P := P.model) M (t.hleft_matched l hl ne)
      have hr := t.hpartner_in_T l hl ne r he
      have := t.hrank_lt r hr
      have := t.hrank_match r hr l he
      omega
    rw [back,pathToLeft,dif_pos hu]
  | succ k ih =>
    rw [back,pathToLeft]
    split_ifs with hu
    · rfl
    · dsimp only; rw [ih]; rfl

def edit (E : Finset (V × V)) : List V → Finset (V × V)
  | [l,r] => insert (l,r) E
  | l :: r :: l' :: rest => edit (insert (l,r) (E.erase (l',r))) (l' :: rest)
  | _ => E

private theorem rec_apply {a b : Prop} {motive : a ∧ b → Sort*}
    (f : ∀ ha hb, motive ⟨ha,hb⟩) (h : a ∧ b) :
    @And.rec a b motive f h = f h.1 h.2 := by cases h; rfl

theorem edit_eq {G : BipartiteGraph V} (M : Matching V G) (p : List V)
    (hp : IsAugmentingPath G M p) :
    edit M.edges p = (augmentMatchingAlong M p hp).matching.edges := by
  induction M, p, hp using augmentMatchingAlong.induct with
  | case1 M l r hp _ _ _ =>
    rw [augmentMatchingAlong,edit]
    rfl
  | case2 M l r l' rest hp step _ ih _ _ =>
    rw [augmentMatchingAlong,edit]
    simpa only [step,augmentingSwapStep,rec_apply,swapAugmentingEdge] using ih

def augment (t : Tree P y M) (l r : V) (hl : l ∈ t.S) (hr : r ∈ P.G.R)
    (hout : r ∉ t.T) (ht : P.model.Tight (labels y) l r) (free : M.IsUnmatchedRight r)
    (tight : P.model.IsTightMatching (labels y) M) :
    { R : Matching V P.G // R.size = M.size + 1 ∧ P.model.IsTightMatching (labels y) R } := by
  let p := back t (t.rank l) l hl le_rfl ++ [r]
  have he : p = augmentingPath t hl (r := r) := by unfold p; rw [back_eq]; rfl
  let es := edit M.edges p
  have hp := augmentingPath_isAugmenting t hl hr hout free ht
  have eq : es = (augmentMatchingAlong M _ hp).matching.edges := by
    unfold es
    rw [he,edit_eq M _ hp]
  have ok : Bipartite.Valid P.G es := by
    rw [eq]
    exact ⟨(augmentMatchingAlong M _ hp).matching.h_subset,(augmentMatchingAlong M _ hp).matching.h_unique_left,(augmentMatchingAlong M _ hp).matching.h_unique_right⟩
  refine ⟨⟨es,ok.1,ok.2.1,ok.2.2⟩,?_,?_⟩
  · change es.card = _
    rw [eq]; exact (augmentMatchingAlong M _ hp).size_eq
  · intro e he'
    exact Hungarian.augment_tight tight hp (Hungarian.forward_tight t hl ht) e (eq ▸ he')

end CLRS.Experiments.Assignment
