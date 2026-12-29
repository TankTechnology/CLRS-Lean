import CLRSLean.FourthEdition.Chapter_08.Section_08_4_Bucket_Sort.CollisionFamily
import CLRSLean.FourthEdition.Chapter_11.Section_11_3_Hash_Functions
import CLRSLean.FourthEdition.Chapter_11.Section_11_5_Perfect_Hashing.Construction.Secondary

/-!
# Perfect hashing on external keys

Both stages hash field elements themselves. Draw one uniform nonzero-slope
affine seed for the primary distribution. In each nonempty row, try independent
uniform affine seeds in order. After the supplied tape runs out, enumerate the
finite family until a seed passes. The table stores just a seed and a slot
array in each row. Empty rows require no secondary evaluation.

The counter charges one hash evaluation per key per candidate, plus one per
key in each distribution pass. Distinctness checks operate on cached hash
values. Their comparisons, seed generation, and persistent allocation are
outside this counter. Space counts the final row records and key slots.
-/

namespace CLRS.Chapter11.ExternalKeys

open CLRS.Probability
open CLRS.Chapter08 (bucket bucket_eq_filter_eq)
open CLRS.Chapter08.CountingExecution (distribute distribute_toList)
open CLRS.Chapter11.PerfectConstruction (checkDistinct checkDistinct_correct)

variable {p : Nat} [Fact p.Prime]

abbrev Seed (p : Nat) := {a : ZMod p // a ≠ 0} × ZMod p

def identitySeed (p : Nat) [Fact p.Prime] : Seed p := (⟨1, one_ne_zero⟩, 0)

instance : Nonempty (Seed p) := ⟨identitySeed p⟩

/-- A zero-length table is never probed. -/
def index (m : Nat) (t : Seed p) (x : ZMod p) := (t.1.val * x + t.2).val % m

def passes (xs : List (ZMod p)) (t : Seed p) :=
  (checkDistinct id (xs.map (index (xs.length ^ 2) t))).1

theorem passes_iff (xs : List (ZMod p)) (t : Seed p) :
    passes xs t = true ↔ (xs.map (index (xs.length ^ 2) t)).Nodup := by
  simp [passes, checkDistinct_correct]

private theorem miss_le_collision {n m : Nat} (a : Fin n → Fin m) :
    indicator (¬ ∀ i j, a i = a j → i = j) ≤ collisionCount a := by
  by_cases h : ∀ i j, a i = a j → i = j
  · rw [indicator, if_neg (not_not.mpr h)]; exact collisionCount_nonneg a
  rw [indicator, if_pos h]
  push Not at h
  obtain ⟨i,j,he,hne⟩ := h
  have hw : ∃ i j, i < j ∧ a i = a j := by
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨i,j,h',he⟩
    · exact ⟨j,i,h',he.symm⟩
  obtain ⟨i,j,hij,he⟩ := hw
  let f (s t : Fin n) : ℝ := if s < t then indicator (a s = a t) else 0
  have hn (s t : Fin n) : 0 ≤ f s t := by unfold f indicator; split_ifs <;> norm_num
  calc
    (1 : ℝ) = f i j := by simp [f, hij, indicator, he]
    _ ≤ ∑ k, f i k := Finset.single_le_sum (fun k _ => hn i k) (Finset.mem_univ _)
    _ ≤ ∑ s, ∑ k, f s k :=
      Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun k _ => hn s k) (Finset.mem_univ _)

private theorem collisions_le {n m : Nat} [NeZero m] (key : Fin n → ZMod p)
    (hk : Function.Injective key) :
    fintypeExpect (fun t : Seed p => collisionCount (affineHashMod p m t ∘ key)) ≤
      fintypeExpect (fun a : Fin n → Fin m => collisionCount a) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  simp only [collisionCount, fintypeExpect_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h, Function.comp_apply, pairCollisionProb i j h.ne (NeZero.pos m)]
    exact affineHashMod_isUniversal p m (Fact.out) _ _ (hk.ne h.ne)
  · simp [if_neg h, fintypeExpect_const Fintype.card_ne_zero]

/-- Uniform affine sampling succeeds with probability at least one half. -/
theorem secondary_failure_probability (xs : List (ZMod p)) (hd : xs.Nodup) :
    fintypeExpect (fun t : Seed p => indicator (passes xs t ≠ true)) ≤ 1 / 2 := by
  by_cases h : 2 ≤ xs.length
  · haveI : NeZero (xs.length ^ 2) := ⟨pow_ne_zero _ (by omega)⟩
    let a (t : Seed p) := affineHashMod p (xs.length ^ 2) t ∘ xs.get
    refine le_trans (b := fintypeExpect (fun t => collisionCount (a t))) ?_
      ((collisions_le xs.get (List.nodup_iff_injective_get.mp hd)).trans
        (expectedCollisions_sq_lt_half h).le)
    apply fintypeExpect_mono
    intro t
    have hp : passes xs t = true ↔ ∀ i j, a t i = a t j → i = j := by
      rw [passes_iff]
      conv_lhs => arg 1; arg 2; rw [← List.ofFn_get xs]
      simp only [List.map_ofFn, List.nodup_ofFn]
      exact forall_congr' fun i => forall_congr' fun j => imp_congr
        (show (a t i).val = (a t j).val ↔ a t i = a t j from Fin.val_inj) Iff.rfl
    simpa only [ne_eq, hp] using miss_le_collision (a t)
  · have hall (t : Seed p) : passes xs t = true := by
      rw [passes_iff]
      cases xs with
      | nil => simp
      | cons x xs => cases xs <;> simp_all
    simp only [ne_eq, hall, not_true_eq_false, indicator, if_false,
      fintypeExpect_const Fintype.card_ne_zero]
    norm_num

/-- A supplied tape of k independent seeds reaches fallback with probability
at most two to the minus k. -/
theorem fallback_probability (xs : List (ZMod p)) (hd : xs.Nodup) (k : Nat) :
    fintypeExpect (fun tape : Fin k → Seed p =>
      indicator (∀ i, passes xs (tape i) ≠ true)) ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp [indicator, fintypeExpect_const Fintype.card_ne_zero]
  | succ k ih =>
    rw [← fintypeExpect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Seed p)), pow_succ']
    have he (s : Seed p × (Fin k → Seed p)) :
        indicator (∀ i, passes xs ((Fin.consEquiv (fun _ : Fin (k+1) => Seed p)) s i) ≠ true) =
          indicator (passes xs s.1 ≠ true) * indicator (∀ i, passes xs (s.2 i) ≠ true) := by
      simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, indicator]
      split_ifs <;> simp_all
    simp_rw [he]
    rw [expect_mul_of_indep (fun t => indicator (passes xs t ≠ true))
      (fun tape : Fin k → Seed p => indicator (∀ i, passes xs (tape i) ≠ true))]
    exact mul_le_mul (secondary_failure_probability xs hd) ih
      (fintypeExpect_nonneg fun _ => by unfold indicator; split <;> norm_num) (by norm_num)

private def family (p : Nat) [Fact p.Prime] : List (Seed p) :=
  let values := List.ofFn (fun j : Fin p => (j.val : ZMod p))
  (values.filterMap (fun a => if h : a ≠ 0 then some ⟨a,h⟩ else none)) ×ˢ values

private theorem family_mem (t : Seed p) : t ∈ family p := by
  have hv (x : ZMod p) : x ∈ List.ofFn (fun j : Fin p => (j.val : ZMod p)) :=
    List.mem_ofFn.mpr ⟨toFin x, ZMod.natCast_zmod_val x⟩
  exact List.mem_product.mpr ⟨List.mem_filterMap.mpr ⟨t.1.val, hv _, dif_pos t.1.property⟩, hv _⟩

private theorem exists_seed (xs : List (ZMod p)) (hd : xs.Nodup) :
    ∃ t : Seed p, passes xs t = true := by
  by_contra! h
  have hh := secondary_failure_probability xs hd
  simp only [indicator, h, fintypeExpect_const Fintype.card_ne_zero] at hh
  norm_num at hh

/-- Each candidate computes all secondary indices once before checking them. -/
def choose (xs : List (ZMod p)) : List (Seed p) → Seed p × Nat
  | [] => (identitySeed p, 0)
  | t :: ts =>
    if passes xs t then (t, xs.length)
    else
      let rest := choose xs ts
      (rest.1, xs.length + rest.2)

theorem choose_passes (xs : List (ZMod p)) (ts : List (Seed p))
    (h : ∃ t ∈ ts, passes xs t = true) : passes xs (choose xs ts).1 = true := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    rw [choose]
    split
    · assumption
    · rename_i hf
      obtain ⟨u,hu,hp⟩ := h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (hf hp).elim
      · exact ih ⟨u,hu,hp⟩

/-- The fallback list adds no evaluations on a successful tape. -/
theorem choose_charge (xs : List (ZMod p)) (ts : List (Seed p)) :
    (choose xs ts).2 =
      ((ts.takeWhile (fun t => !(passes xs t))).length + if ts.any (passes xs) then 1 else 0) *
        xs.length := by
  induction ts with
  | nil => simp [choose]
  | cons t ts ih =>
    cases h : passes xs t <;> simp [choose, h, ih]
    ring

/-- Enumerate the fallback family only after the supplied seeds fail. -/
def retry (xs : List (ZMod p)) : List (Seed p) → Seed p × Nat
  | [] => choose xs (family p)
  | t :: ts =>
    if passes xs t then (t, xs.length)
    else
      let rest := retry xs ts
      (rest.1, xs.length + rest.2)

private theorem retry_eq (xs : List (ZMod p)) (ts : List (Seed p)) :
    retry xs ts = choose xs (ts ++ family p) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [retry, List.cons_append, choose, ih]

theorem retry_charge (xs : List (ZMod p)) (ts : List (Seed p)) (hd : xs.Nodup) :
    (retry xs ts).2 =
      (((ts ++ family p).takeWhile (fun t => !(passes xs t))).length + 1) * xs.length := by
  obtain ⟨t,ht⟩ := exists_seed xs hd
  rw [retry_eq, choose_charge, if_pos (List.any_eq_true.mpr ⟨t,
    List.mem_append_right _ (family_mem t), ht⟩)]

private theorem retry_passes (xs : List (ZMod p)) (ts : List (Seed p)) (hd : xs.Nodup) :
    passes xs (retry xs ts).1 = true := by
  obtain ⟨t,ht⟩ := exists_seed xs hd
  rw [retry_eq]
  exact choose_passes _ _ ⟨t, List.mem_append_right _ (family_mem t), ht⟩

private def distributeKeys (m : Nat) (t : Seed p) (xs : List (ZMod p)) :=
  distribute (index m t) xs (Array.replicate m [])

private theorem distributed (m : Nat) (t : Seed p) (xs : List (ZMod p))
    (i : Nat) (hi : i < m) :
    (distributeKeys m t xs).buckets[i]? = some (bucket (index m t) xs i) := by
  rw [← Array.getElem?_toList, distributeKeys, distribute_toList, List.getElem?_map,
    List.getElem?_range hi]
  rfl

structure Row (p : Nat) where
  seed : Seed p
  slots : Array (Option (ZMod p))
  hashes : Nat

def buildRow (xs : List (ZMod p)) (ts : List (Seed p)) : Row p :=
  if xs.isEmpty then ⟨identitySeed p, #[], 0⟩
  else
    let r := retry xs ts
    let d := distributeKeys (xs.length ^ 2) r.1 xs
    ⟨r.1, d.buckets.map List.head?, r.2 + d.inputs⟩

theorem row_space (xs : List (ZMod p)) (ts : List (Seed p)) :
    (buildRow xs ts).slots.size = xs.length ^ 2 := by
  cases xs <;> simp [buildRow, distributeKeys]

theorem row_hashes (xs : List (ZMod p)) (ts : List (Seed p)) :
    (buildRow xs ts).hashes = if xs.isEmpty then 0 else (retry xs ts).2 + xs.length := by
  cases xs <;> simp [buildRow, distributeKeys]

def readRow (r : Row p) (x : ZMod p) : Bool :=
  r.slots[index r.slots.size r.seed x]? == some (some x)

private theorem readRow_iff (xs : List (ZMod p)) (ts : List (Seed p)) (x : ZMod p)
    (hd : xs.Nodup) : readRow (buildRow xs ts) x = true ↔ x ∈ xs := by
  by_cases hn : xs = []
  · simp [hn, readRow, buildRow]
  let m := xs.length ^ 2
  let t := (retry xs ts).1
  let b := bucket (index m t) xs (index m t x)
  have hm : 0 < m := pow_pos (List.length_pos_iff.mpr hn) _
  have hi : index m t x < m := Nat.mod_lt _ hm
  have hs : (buildRow xs ts).slots = (distributeKeys m t xs).buckets.map List.head? := by
    simp [buildRow, hn, m, t]
  have ht : (buildRow xs ts).seed = t := by simp [buildRow, hn, t]
  rw [readRow, beq_iff_eq, row_space, ht, hs, Array.getElem?_map, distributed _ _ _ _ hi]
  change some b.head? = some (some x) ↔ _
  rw [Option.some.injEq, List.head?_eq_some_iff]
  have hb (y : ZMod p) : y ∈ b ↔ y ∈ xs ∧ index m t y = index m t x := by
    simp [b, bucket_eq_filter_eq]
  constructor
  · rintro ⟨ys,he⟩
    exact ((hb _).mp (by rw [he]; simp)).1
  · intro hx
    have hm' := (hb x).mpr ⟨hx,rfl⟩
    have hinj := (List.nodup_map_iff_inj_on hd).mp
      ((passes_iff xs t).mp (retry_passes xs ts hd))
    cases he : b with
    | nil => simp [he] at hm'
    | cons y ys =>
      obtain ⟨hy,heq⟩ := (hb y).mp (by rw [he]; simp)
      exact ⟨ys, congrArg (· :: ys) (hinj y hy x hx heq)⟩

structure Table (p : Nat) where
  seed : Seed p
  rows : Array (Row p)
  primaryHashes : Nat

def build (xs : List (ZMod p)) (t : Seed p) (tapes : Fin xs.length → List (Seed p)) :
    Table p :=
  let d := distributeKeys xs.length t xs
  ⟨t, Array.ofFn (fun i : Fin xs.length =>
    buildRow (d.buckets[i.val]?.getD []) (tapes i)), d.inputs⟩

def Table.hashes (table : Table p) : Nat :=
  table.primaryHashes + ∑ j : Fin table.rows.size, table.rows[j].hashes

def Table.space (table : Table p) : Nat :=
  table.rows.size + ∑ j : Fin table.rows.size, table.rows[j].slots.size

structure Reply where
  found : Bool
  probes : Nat
  hashes : Nat
  deriving DecidableEq

def lookup (table : Table p) (x : ZMod p) : Reply :=
  if table.rows.isEmpty then ⟨false,0,0⟩ else
  match table.rows[index table.rows.size table.seed x]? with
  | none => ⟨false,1,1⟩
  | some r =>
    if r.slots.isEmpty then ⟨false,1,1⟩
    else ⟨readRow r x,2,2⟩

theorem lookup_cost (table : Table p) (x : ZMod p) :
    (lookup table x).probes ≤ 2 ∧ (lookup table x).hashes = (lookup table x).probes := by
  unfold lookup
  split
  · decide
  · split
    · decide
    · split <;> simp

theorem build_lookup (xs : List (ZMod p)) (t : Seed p) (tapes : Fin xs.length → List (Seed p))
    (x : ZMod p) (hd : xs.Nodup) :
    (lookup (build xs t tapes) x).found = true ↔ x ∈ xs := by
  by_cases hn : xs = []
  · subst xs
    simp [lookup, build]
  let j := index xs.length t x
  have hj : j < xs.length := Nat.mod_lt _ (List.length_pos_iff.mpr hn)
  let b := bucket (index xs.length t) xs j
  have hb : b.Nodup := by unfold b; rw [bucket_eq_filter_eq]; exact hd.filter _
  have hx : x ∈ b ↔ x ∈ xs := by simp [b, j, bucket_eq_filter_eq]
  have hrow := readRow_iff b (tapes ⟨j,hj⟩) x hb
  rw [lookup, if_neg (by simp [build, hn])]
  unfold j at hj
  simp only [build, Array.size_ofFn, Array.getElem?_ofFn, dif_pos hj, distributed _ _ _ _ hj,
    Option.getD_some]
  split
  · rename_i he
    rw [Array.isEmpty_iff] at he
    have he := congrArg Array.size he
    rw [row_space] at he
    have : b = [] := by simpa [b, j] using he
    rw [← hx, this]
    simp
  · exact hrow.trans hx

private theorem table_stats (xs : List (ZMod p)) (t : Seed p)
    (tapes : Fin xs.length → List (Seed p)) :
    let row := fun j : Fin xs.length => buildRow (bucket (index xs.length t) xs j.val) (tapes j)
    (build xs t tapes).space = xs.length + ∑ j, (row j).slots.size ∧
    (build xs t tapes).hashes = xs.length + ∑ j, (row j).hashes := by
  let b := distributeKeys xs.length t xs
  let rows := fun j : Fin xs.length => buildRow (b.buckets[j.val]?.getD []) (tapes j)
  have aux (f : Row p → Nat) :
      (∑ j : Fin (Array.ofFn rows).size, f (Array.ofFn rows)[j]) =
      ∑ j : Fin xs.length, f (buildRow (bucket (index xs.length t) xs j.val) (tapes j)) := by
    apply Fintype.sum_equiv (finCongr (Array.size_ofFn (f := rows))) _ _
    intro j
    have hj : j.val < xs.length := by simpa using j.isLt
    change f ((Array.ofFn rows)[j.val]) = _
    simp only [Array.getElem_ofFn, rows, b, distributed _ _ _ _ hj, Option.getD_some]
    rfl
  have hs : (Array.ofFn rows).size = xs.length := by simp
  have hb : b.inputs = xs.length := by simp [b, distributeKeys]
  exact ⟨congrArg₂ Nat.add hs (aux (fun r => r.slots.size)),
    congrArg₂ Nat.add hb (aux Row.hashes)⟩

theorem build_hashes (xs : List (ZMod p)) (t : Seed p)
    (tapes : Fin xs.length → List (Seed p)) :
    (build xs t tapes).hashes = xs.length + ∑ j : Fin xs.length,
      let b := bucket (index xs.length t) xs j.val
      if b.isEmpty then 0 else (retry b (tapes j)).2 + b.length := by
  rw [(table_stats xs t tapes).2]
  simp only [row_hashes]

/-- Occupancy counts refer to the actual table. Tape choices do not change space. -/
theorem build_space (xs : List (ZMod p)) (t : Seed p)
    (tapes : Fin xs.length → List (Seed p)) :
    (build xs t tapes).space = xs.length +
      ∑ j : Fin xs.length, (bucket (index xs.length t) xs j.val).length ^ 2 := by
  rw [(table_stats xs t tapes).1]
  simp only [row_space]

/-- Expected final space includes one record per primary row and all slots. -/
theorem expected_space (xs : List (ZMod p)) (hd : xs.Nodup)
    (tapes : Seed p → Fin xs.length → List (Seed p)) :
    fintypeExpect (fun t : Seed p => ((build xs t (tapes t)).space : ℝ)) ≤ 3 * xs.length := by
  by_cases hn : xs.length = 0
  · replace hn := List.length_eq_zero_iff.mp hn
    subst xs
    simp [build_space, fintypeExpect_const Fintype.card_ne_zero]
  haveI : NeZero xs.length := ⟨hn⟩
  let assign (t : Seed p) := affineHashMod p xs.length t ∘ xs.get
  have hu : Chapter08.CollisionBound assign := fun i j hij =>
    affineHashMod_isUniversal p xs.length Fact.out _ _
      ((List.nodup_iff_injective_get.mp hd).ne hij)
  have he (t : Seed p) :
      ((build xs t (tapes t)).space : ℝ) = xs.length + Chapter08.bucketSecondMoment (assign t) := by
    rw [build_space, Chapter08.bucketSecondMoment]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Chapter08.bucketOccupancy_eq_card, ← Chapter08.bucket_length_eq_card,
      bucket_eq_filter_eq, bucket_eq_filter_eq]
    conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [← List.ofFn_get xs, List.ofFn_eq_map]
    rw [List.filter_map, List.length_map]
    rfl
  simp_rw [he]
  rw [fintypeExpect_add, fintypeExpect_const Fintype.card_ne_zero]
  have hq := Chapter08.collisionFamily_secondMoment_le (Nat.pos_of_ne_zero hn) assign hu
  rw [Chapter08.expectedBucketQuadraticCost_self_eq _ (Nat.pos_of_ne_zero hn)] at hq
  linarith

/-- A nonempty row evaluates more candidates than the tape supplies exactly
when all entries on the tape fail. -/
theorem retry_exhausted (xs : List (ZMod p)) (hd : xs.Nodup) (hn : xs ≠ [])
    (ts : List (Seed p)) :
    ts.length * xs.length < (retry xs ts).2 ↔ ∀ t ∈ ts, passes xs t ≠ true := by
  have hx := List.length_pos_iff.mpr hn
  induction ts with
  | nil =>
    rw [retry_charge _ _ hd]
    simp only [List.length_nil, zero_mul, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      iff_true]
    positivity
  | cons t ts ih =>
    rw [retry, List.length_cons, Nat.succ_mul, List.forall_mem_cons]
    cases passes xs t with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, if_false, ne_eq, not_false_eq_true, true_and]
      rw [Nat.add_comm (ts.length * xs.length), Nat.add_lt_add_iff_left]
      exact ih

/-- The tail estimate applies directly to the hash count of the executable
selection loop, including the first evaluation on an exhausted tape. -/
theorem retry_cost_tail (xs : List (ZMod p)) (hd : xs.Nodup) (hn : xs ≠ []) (k : Nat) :
    fintypeExpect (fun tape : Fin k → Seed p =>
      indicator (k * xs.length < (retry xs (List.ofFn tape)).2)) ≤ (1 / 2 : ℝ) ^ k := by
  refine le_trans (le_of_eq ?_) (fallback_probability xs hd k)
  refine congrArg fintypeExpect (funext fun tape => ?_)
  have he := retry_exhausted xs hd hn (List.ofFn tape)
  simp only [List.length_ofFn, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at he
  simp only [indicator, he]

end CLRS.Chapter11.ExternalKeys
