import CLRSLean.FourthEdition.Chapter_27.Section_27_2_Maintaining_A_Search_List

/-!
# Scans and adjacent exchanges

A walk witnesses exactly how many adjacent swaps occur, including redundant
moves. Removing matching heads reduces the shortest walk to one pull to the
front followed by a shortest walk on the tails.
-/
namespace CLRS.SearchList
variable {α : Type} [DecidableEq α] {x y : α} {L M N : List α} {i j : ℕ}

private lemma sameKeys (hp : L.Perm M) : L.toFinset = M.toFinset := by
  ext a
  simpa using (hp.mem_iff (a := a))

private lemma prefix_length (x : α) (L : List α) :
    (L.takeWhile (fun c => decide (c ≠ x))).length = L.idxOf x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : a = x
    · subst a
      simp
    · simpa [List.takeWhile, h, List.idxOf_cons_ne _ h] using ih

theorem position_eq_idxOf (hd : L.Nodup) (hx : x ∈ L) :
    position x L = L.idxOf x := by
  have h : (L.toFinset.filter (fun a => before a x L)) =
      (L.takeWhile (fun c => decide (c ≠ x))).toFinset := by
    ext a
    simp only [List.mem_toFinset, Finset.mem_filter]
    exact ⟨fun t => t.2.2, fun ha => ⟨(List.takeWhile_sublist _).subset ha, hx, ha⟩⟩
  rw [position, h, List.toFinset_card_of_nodup (hd.sublist (List.takeWhile_sublist _)),
    prefix_length]

/-- Each application of exchange costs one. A common prefix costs nothing. -/
inductive Walk : List α → List α → ℕ → Prop where
  | stay (L : List α) : Walk L L 0
  | exchange (x y : α) (L : List α) : Walk (x :: y :: L) (y :: x :: L) 1
  | under (x : α) {L M : List α} {i : ℕ} : Walk L M i → Walk (x :: L) (x :: M) i
  | join {L M N : List α} {i j : ℕ} : Walk L M i → Walk M N j → Walk L N (i+j)

omit [DecidableEq α] in
lemma Walk.perm (h : Walk L M i) : L.Perm M := by
  induction h with
  | stay => exact List.Perm.refl _
  | exchange => exact List.Perm.swap _ _ _
  | under _ _ ih => exact ih.cons _
  | join _ _ h₁ h₂ => exact h₁.trans h₂

lemma pull (hx : x ∈ L) : Walk L (moveToFront x L) (L.idxOf x) := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    by_cases h : a = x
    · subst a
      simpa [moveToFront] using (Walk.stay (x :: L))
    · have h' : x ∈ L := List.mem_of_ne_of_mem (Ne.symm h) hx
      rw [List.idxOf_cons_ne _ h, moveToFront, List.erase_cons_tail (by simp [h])]
      exact (Walk.under a (ih h')).join (Walk.exchange _ _ _)

private lemma common_head (h₁ : x ∉ L) (h₂ : x ∉ M) :
    invDist (x :: L) (x :: M) = invDist L M := by
  unfold invDist
  rw [List.toFinset_cons, Finset.sum_insert (by simpa using h₁)]
  simp only [before_cons, ne_eq, not_true_eq_false, false_and, and_false,
    Finset.filter_false, Finset.card_empty, zero_add]
  apply Finset.sum_congr rfl
  intro a ha
  have hax : a ≠ x := by rintro rfl; exact h₁ (by simpa using ha)
  congr 1
  ext b
  by_cases hb : b = x
  · subst b
    simp [h₁]
  · simp [hax, hax.symm, hb, Ne.symm hb]
    grind [before_mem_right]

private lemma front_step (hx : x ∈ L) (hp : L.Perm (x :: M)) (hd : L.Nodup) :
    invDist L (x :: M) = invDist (L.erase x) M + L.idxOf x := by
  have hd' := (List.nodup_cons.mp ((List.perm_cons_erase hx).nodup_iff.mp hd)).1
  have hd'' := (List.nodup_cons.mp (hp.nodup_iff.mp hd)).1
  have h := invDist_moveToFront_add_pos hx (List.mem_cons_self : x ∈ x :: M) (sameKeys hp)
  have hc : commonBefore x L (x :: M) = 0 := by simp [commonBefore, before_cons]
  rw [hc, mul_zero, add_zero, position_eq_idxOf hd hx, moveToFront,
    common_head hd' hd''] at h
  exact h.symm

theorem Walk.lower (h : Walk L M i) (hd : L.Nodup) : invDist L M ≤ i := by
  induction h with
  | stay => simp [invDist_self_zero]
  | exchange x y L =>
    have hxy : x ≠ y := fun he => (List.nodup_cons.mp hd).1 (by simp [he])
    rw [front_step (by simp) (List.Perm.swap _ _ _) hd, List.idxOf_cons_ne _ hxy,
      List.erase_cons_tail (by simp [hxy])]
    simp [invDist_self_zero]
  | under x h ih =>
    rw [common_head (List.nodup_cons.mp hd).1 (List.nodup_cons.mp (h.perm.cons x |>.nodup_iff.mp hd)).1]
    exact ih (List.nodup_cons.mp hd).2
  | join h₁ h₂ ih₁ ih₂ =>
    exact (invDist_triangle (sameKeys h₁.perm) (sameKeys h₂.perm)).trans
      (Nat.add_le_add (ih₁ hd) (ih₂ (h₁.perm.nodup_iff.mp hd)))

theorem shortest (hd : L.Nodup) (hp : L.Perm M) : Walk L M (invDist L M) := by
  induction M generalizing L with
  | nil =>
    have : L = [] := List.eq_nil_of_length_eq_zero hp.length_eq
    subst L
    rw [invDist_self_zero]
    exact .stay _
  | cons x M ih =>
    have hx := hp.mem_iff.mpr (List.mem_cons_self : x ∈ x :: M)
    have he := (List.perm_cons_erase hx).symm.trans hp
    rw [front_step hx hp hd, Nat.add_comm]
    exact (pull hx).join (.under _ (ih (hd.erase x) (List.Perm.cons_inv he)))

theorem invDist_minimum (hd : L.Nodup) (hp : L.Perm M) :
    IsLeast {n | Walk L M n} (invDist L M) :=
  ⟨shortest hd hp, fun _ h => Walk.lower h hd⟩

/-- Each response first scans to the requested key, then performs an arbitrary
sequence of adjacent swaps. Future requests may influence all choices. -/
inductive Trace : List α → List α → ℕ → Prop where
  | done (L : List α) : Trace [] L 0
  | step {x : α} {xs L M : List α} {i j : ℕ} :
    x ∈ L → Walk L M i → Trace xs M j → Trace (x :: xs) L (L.idxOf x + 1 + i + j)

/-- The physical cost of pulling each requested key to the front. -/
def scanPull : List α → List α → ℕ
  | [], _ => 0
  | a :: xs, L => L.idxOf a + 1 + L.idxOf a + scanPull xs (moveToFront a L)

lemma scanPull_trace {xs : List α} (h : ∀ a ∈ xs, a ∈ L) : Trace xs L (scanPull xs L) := by
  induction xs generalizing L with
  | nil => exact .done _
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    exact .step ha (pull ha) (ih fun b hb => (pull ha).perm.mem_iff.mp (h b (by simp [hb])))

theorem trace_competitive {xs : List α} (h : Trace xs M i) (hd : L.Nodup) (hp : L.Perm M) :
    scanPull xs L ≤ 4 * i + 2 * invDist L M := by
  induction h generalizing L with
  | done => simp [scanPull]
  | @step x xs M N i j hx walk _ ih =>
    have hxL := hp.mem_iff.mpr hx
    have ht := (pull hxL).perm
    have hp' := ht.symm.trans (hp.trans walk.perm)
    have bound := mtf_step_four_competitive x L M N hxL hx (sameKeys hp) (sameKeys hp')
    have hm := hp.nodup_iff.mp hd
    rw [mtfCost, strategyCost, scanCost, position_eq_idxOf hd hxL, position_eq_idxOf hm hx] at bound
    have := walk.lower hm
    have tail := ih (ht.nodup_iff.mp hd) hp'
    rw [scanPull]
    omega

end CLRS.SearchList
