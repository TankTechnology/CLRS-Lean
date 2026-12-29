import CLRSLean.FourthEdition.Chapter_11.Section_11_5_Perfect_Hashing.Construction.TwoLevel

/-!
# Querying a constructed two-level perfect hash table

The constructor stores exactly the dense keys `Fin n`, distributed into
primary payload lists. A final pass records each key's position within its
list in a rank array and copies the lists to indexed rows. The rank is an
input to the selected hash. The returned key is read using the *output* of
the selected secondary slot.

We count indexed reads, including the extra rank and payload indirections,
but exclude arithmetic and evaluation of the supplied hash functions.
This representation uses a linear-size auxiliary index for a dense domain.
The final adapter accepts other key types given an explicit encoding and
compares the key in the probed slot with the query.
-/

namespace CLRS.Chapter11.PerfectConstruction
open CLRS.Probability

variable {n t : Nat} {a : Fin n → Fin n}

/-- Write the local indices in one bucket, counting each indexed write. -/
def rankRow (offset : Nat) : List (Fin n) → Array Nat → Array Nat × Nat
  | [], rs => (rs, 0)
  | x :: xs, rs =>
    let tail := rankRow (offset + 1) xs rs
    (tail.1.setIfInBounds x.val offset, tail.2 + 1)

@[simp] theorem rankRow_size (o : Nat) (xs : List (Fin n)) (rs : Array Nat) :
    (rankRow o xs rs).1.size = rs.size := by
  induction xs generalizing o <;> simp [rankRow, *]

@[simp] theorem rankRow_work (o : Nat) (xs : List (Fin n)) (rs : Array Nat) :
    (rankRow o xs rs).2 = xs.length := by
  induction xs generalizing o <;> simp [rankRow, *]

private theorem rankRow_get (o : Nat) (xs : List (Fin n)) (rs : Array Nat)
    (h : rs.size = n) (x : Fin n) :
    (rankRow o xs rs).1[x.val]? =
      if x ∈ xs then some (o + xs.idxOf x) else rs[x.val]? := by
  induction xs generalizing o with
  | nil => simp [rankRow]
  | cons y ys ih =>
    simp only [rankRow, Array.getElem?_setIfInBounds, rankRow_size, h]
    by_cases hy : y = x
    · subst y
      simp
    · have hne : y.val ≠ x.val := fun he => hy (Fin.ext he)
      rw [if_neg hne, ih, List.idxOf_cons_ne ys hy]
      simp [Ne.symm hy, Nat.add_right_comm, Nat.add_assoc]

/-- Visit each primary bucket and index all its keys. -/
def rankBuckets : List (List (Fin n)) → Array Nat → Array Nat × Nat
  | [], rs => (rs, 0)
  | row :: bs, rs =>
    let rest := rankBuckets bs rs
    let here := rankRow 0 row rest.1
    (here.1, 1 + here.2 + rest.2)

@[simp] theorem rankBuckets_size (bs : List (List (Fin n))) (rs : Array Nat) :
    (rankBuckets bs rs).1.size = rs.size := by
  induction bs <;> simp [rankBuckets, *]

@[simp] theorem rankBuckets_work (bs : List (List (Fin n))) (rs : Array Nat) :
    (rankBuckets bs rs).2 = bs.length + bs.flatten.length := by
  induction bs <;> simp [rankBuckets, *]
  omega

private theorem rankBuckets_get (bs : List (List (Fin n))) (rs : Array Nat)
    (h : rs.size = n) (x : Fin n) (row : List (Fin n)) (hmem : x ∈ row)
    (hr : row ∈ bs) (hunique : ∀ b ∈ bs, x ∈ b → b = row) :
    (rankBuckets bs rs).1[x.val]? = some (row.idxOf x) := by
  induction bs with
  | nil => simp at hr
  | cons b bs ih =>
    simp only [rankBuckets]
    rw [rankRow_get _ _ _ (by simpa using h)]
    by_cases hx : x ∈ b
    · rw [hunique b (by simp) hx]
      simp [hmem]
    · have hne : row ≠ b := by rintro rfl; contradiction
      exact (if_neg hx).trans (ih ((List.mem_cons.mp hr).resolve_left hne)
        (fun c hc => hunique c (by simp [hc])))

/-- Copy the payload lists to indexed rows. Charge a row push and one
copy per key. -/
def copyRows : List (List (Fin n)) → Array (Array (Fin n)) → Array (Array (Fin n)) × Nat
  | [], out => (out, 0)
  | row :: bs, out =>
    let here := row.toArray
    let tail := copyRows bs (out.push here)
    (tail.1, 1 + here.size + tail.2)

theorem copyRows_result (bs : List (List (Fin n))) (out : Array (Array (Fin n))) :
    (copyRows bs out).1.toList = out.toList ++ bs.map List.toArray := by
  induction bs generalizing out <;> simp [copyRows, *, List.append_assoc]

theorem copyRows_work (bs : List (List (Fin n))) (out : Array (Array (Fin n))) :
    (copyRows bs out).2 = bs.length + bs.flatten.length := by
  induction bs generalizing out <;> simp [copyRows, *]
  omega


/-- The primary row selected by the hash contains the queried key. -/
private theorem mem_row (a : Fin n → Fin n) (x : Fin n) :
    x ∈ (preparePrimary a).buckets[(a x).val]'(by simp) := by
  obtain ⟨i, hi⟩ := preparePrimary_covers a x
  exact List.mem_iff_getElem.mpr ⟨i.val, _, hi⟩

private theorem row_unique (a : Fin n → Fin n) (x : Fin n)
    (b : List (Fin n)) (hb : b ∈ (preparePrimary a).buckets.toList) (hx : x ∈ b) :
    b = (preparePrimary a).buckets[(a x).val]'(by simp) := by
  rw [preparePrimary_buckets] at hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  have he : (a x).val = i := by simpa [Chapter08.bucket] using hx
  simp only [← Array.getElem_toList, preparePrimary_buckets, List.getElem_map,
    List.getElem_range]
  rw [he]

/-- The proof about row sizes lets lookup use the cached array length
at runtime. No bucket distribution or list traversal occurs in lookup. -/
structure Indexed {n : Nat} (a : Fin n → Fin n) where
  table : TwoLevel a
  ranks : Array Nat
  rows : Array (Array (Fin n))
  size_ok : ∀ j : Fin n, (rows[j.val]?.getD #[]).size = bucketCard a j
  work : Nat

private theorem copyRows_get (a : Fin n → Fin n) (j : Fin n) :
    (copyRows (preparePrimary a).buckets.toList #[]).1[j.val]?.getD #[] =
      ((preparePrimary a).buckets[j.val]'(by simp)).toArray := by
  rw [← Array.getElem?_toList, copyRows_result]
  simp only [List.nil_append, List.getElem?_map, Array.getElem?_toList]
  rw [Array.getElem?_eq_getElem (by simp)]
  rfl

/-- Add a dense rank directory and indexed payload rows to the returned table. -/
def buildIndexed (a : Fin n → Fin n) (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) :
    Indexed a :=
  let b := buildTwoLevel a A
  let bs := b.primary.buckets.toList
  let rs := rankBuckets bs (Array.replicate n 0)
  let rows := copyRows bs #[]
  ⟨b, rs.1, rows.1, fun j => by
    change ((copyRows (preparePrimary a).buckets.toList #[]).1[j.val]?.getD #[]).size = _
    rw [copyRows_get]
    simp [preparePrimary_bucket_length],
   b.work + n + rs.2 + rows.2⟩

theorem buildIndexed_work (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) :
    (buildIndexed a A).work = (buildTwoLevel a A).work + 5 * n := by
  simp only [buildIndexed, rankBuckets_work, copyRows_work, Array.length_toList]
  change (buildTwoLevel a A).work + n +
    ((preparePrimary a).buckets.size + (preparePrimary a).buckets.toList.flatten.length) +
    ((preparePrimary a).buckets.size + (preparePrimary a).buckets.toList.flatten.length) = _
  rw [preparePrimary_total_length, preparePrimary_bucket_size]
  omega

/-- Extra array cells comprise n ranks, n row headers, and n payloads. -/
theorem buildIndexed_space (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) :
    let b := buildIndexed a A
    b.ranks.size = n ∧ b.rows.size = n ∧ (b.rows.toList.map Array.size).sum = n := by
  simp only [buildIndexed, rankBuckets_size, Array.size_replicate]
  simp only [← Array.length_toList,
    copyRows_result, List.nil_append, List.length_map, List.map_map]
  change True ∧ (preparePrimary a).buckets.toList.length = n ∧
    ((preparePrimary a).buckets.toList.map (Array.size ∘ List.toArray)).sum = n
  simpa [Function.comp_def, List.length_flatten] using preparePrimary_total_length a

theorem expected_buildIndexed_work_lt (hn : 0 < n) (t : Nat) :
    fintypeExpect (fun a : Fin n → Fin n =>
      fintypeExpect (fun A : (j : Fin n) → Fin t → Hash (bucketCard a j) =>
        ((buildIndexed a A).work : ℝ))) < 50 * (n : ℝ) := by
  classical
  have hi (a : Fin n → Fin n) :
      fintypeExpect (fun A : (j : Fin n) → Fin t → Hash (bucketCard a j) =>
        ((buildIndexed a A).work : ℝ)) =
      fintypeExpect (fun A : (j : Fin n) → Fin t → Hash (bucketCard a j) =>
        ((buildTwoLevel a A).work : ℝ)) + 5 * (n : ℝ) := by
    haveI (j : Fin n) : Nonempty (Fin t → Hash (bucketCard a j)) :=
      ⟨fun _ => fallback (bucketCard a j)⟩
    simp_rw [buildIndexed_work, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [fintypeExpect_add, fintypeExpect_const Fintype.card_ne_zero]
  haveI : Nonempty (Fin n → Fin n) := ⟨id⟩
  simp_rw [hi]
  rw [fintypeExpect_add, fintypeExpect_const Fintype.card_ne_zero]
  linarith [expected_buildTwoLevel_work_lt hn t]


private theorem ranks_get (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (x : Fin n) :
    (buildIndexed a A).ranks[x.val]? =
      some (((preparePrimary a).buckets[(a x).val]'(by simp)).idxOf x) := by
  apply rankBuckets_get _ _ (by simp) _ _ (mem_row a x) _ (row_unique a x)
  rw [List.mem_iff_getElem]
  exact ⟨(a x).val, by simp, Array.getElem_toList (by simp)⟩

private theorem assembly_get (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (j : Fin n) :
    (buildTwoLevel a A).secondary.buckets[j.val]? = some ⟨j, buildTrace (A j)⟩ := by
  change (assemble (bucketCard a) A (List.finRange n) #[]).buckets[j.val]? = _
  rw [← Array.getElem?_toList, assemble_result]
  simp only [List.nil_append, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp),
    List.getElem_finRange]
  rfl

/-- Charge each indexed read, including a failed bounds check. -/
def probe (xs : Array α) (i : Nat) : Option α × Nat := (xs[i]?, 1)

/-- Only a successful read executes its continuation. -/
def afterProbe (r : Option α × Nat) (f : α → Option β × Nat) : Option β × Nat :=
  match r.1 with
  | none => (none, r.2)
  | some x =>
      let next := f x
      (next.1, r.2 + next.2)

/-- Read the selected slot, then follow its stored index to the payload. -/
def Indexed.readSlot (b : Indexed a) (e : Σ j : Fin n, Build (bucketCard a j))
    (i : Nat) : Option (Fin n) × Nat :=
  let row := probe b.rows e.1.val
  let xs := row.1.getD #[]
  let rest :=
    if hi : i < xs.size then
      let localKey : Fin (bucketCard a e.1) := ⟨i, hi.trans_eq (b.size_ok e.1)⟩
      let slot := probe e.2.selected.slots (e.2.selected.hash localKey).val
      afterProbe (slot.1.join, slot.2) fun y => probe xs y.val
    else (none, 0)
  (rest.1, row.2 + rest.2)

/-- Look up an original dense key. Both the local index and the secondary
table entry are read from the returned data structure. -/
def Indexed.lookup (b : Indexed a) (x : Fin n) : Option (Fin n) × Nat :=
  afterProbe (probe b.ranks x.val) fun i =>
    afterProbe (probe b.table.secondary.buckets (a x).val) fun e => b.readSlot e i

private theorem readSlot_correct (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (j : Fin n) (i : Fin (bucketCard a j)) :
    (buildIndexed a A).readSlot ⟨j, buildTrace (A j)⟩ i.val =
      (some (((preparePrimary a).buckets[j.val]'(by simp))[i.val]'(by
        rw [preparePrimary_bucket_length]; exact i.isLt)), 3) := by
  have he : (⟨j, buildTrace (A j)⟩ : Σ k : Fin n, Build (bucketCard a k)) ∈
      (buildTwoLevel a A).secondary.buckets.toList := by
    apply List.mem_of_getElem?
    rw [Array.getElem?_toList]
    exact assembly_get a A j
  have hs := buildTwoLevel_stores a A ⟨j, buildTrace (A j)⟩ he i
  have hrow : (buildIndexed a A).rows[j.val]?.getD #[] =
      ((preparePrimary a).buckets[j.val]'(by simp)).toArray := copyRows_get a j
  have hi : i.val < ((buildIndexed a A).rows[j.val]?.getD #[]).size := by
    rw [(buildIndexed a A).size_ok]
    exact i.isLt
  simp only [Indexed.readSlot, probe, dif_pos hi]
  simp only at hs
  rw [hs]
  simp [afterProbe, hrow, List.getElem?_eq_getElem
    (show i.val < ((preparePrimary a).buckets[j.val]'(by simp)).length by
      rw [preparePrimary_bucket_length]; exact i.isLt)]

/-- Every dense key traverses the actual selected slot in exactly five
indexed probes: rank, bucket record, row, secondary slot and payload. -/
theorem buildIndexed_lookup (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (x : Fin n) :
    (buildIndexed a A).lookup x = (some x, 5) := by
  let row := (preparePrimary a).buckets[(a x).val]'(by simp)
  have hi : row.idxOf x < row.length := List.idxOf_lt_length_of_mem (mem_row a x)
  let i : Fin (bucketCard a (a x)) := ⟨row.idxOf x, hi.trans_eq (preparePrimary_bucket_length _ _)⟩
  have hs := readSlot_correct a A (a x) i
  change (buildIndexed a A).readSlot _ _ = (some row[row.idxOf x], 3) at hs
  rw [List.getElem_idxOf] at hs
  have he : (buildIndexed a A).table.secondary.buckets[(a x).val]? =
      some ⟨a x, buildTrace (A (a x))⟩ := assembly_get a A _
  simp only [Indexed.lookup, probe, ranks_get, he, afterProbe]
  rw [hs]

  rfl

/-- Supply an encoder for external keys and an array of keys in dense order.
The encoder can return a candidate even for a nonmember. Check the payload
before reporting a hit. The key array costs n cells. Encoding and equality
tests are outside the indexed-read count. -/
def Indexed.lookupKey {K : Type} [DecidableEq K] (b : Indexed a)
    (keys : Vector K n) (encode : K → Option (Fin n)) (x : K) : Option K × Nat :=
  match encode x with
  | none => (none, 0)
  | some i =>
    afterProbe (b.lookup i) fun j =>
      let v := probe keys.toArray j.val
      (if v.1 = some x then some x else none, v.2)

theorem buildIndexed_lookupKey {K : Type} [DecidableEq K] (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (keys : Vector K n)
    (encode : K → Option (Fin n)) (h : ∀ i : Fin n, encode keys[i.val] = some i) (x : K) :
    ((buildIndexed a A).lookupKey keys encode x).1 = some x ↔ ∃ i : Fin n, keys[i.val] = x := by
  rw [Indexed.lookupKey]
  cases he : encode x with
  | none =>
    exact ⟨by simp, by rintro ⟨i,rfl⟩; rw [h] at he; contradiction⟩
  | some i =>
    simp only [buildIndexed_lookup, afterProbe]
    have hv : keys.toArray[i.val]? = some keys[i.val] := by
      rw [Array.getElem?_eq_getElem (by simp)]
      rfl
    simp only [probe, hv, Option.some.injEq]
    split
    next hx => exact ⟨fun _ => ⟨i, hx⟩, fun _ => rfl⟩
    next hx =>
      refine ⟨by simp, ?_⟩
      rintro ⟨j, rfl⟩
      rw [h] at he
      exact (hx (by rw [Option.some.inj he])).elim

theorem buildIndexed_lookupKey_probes {K : Type} [DecidableEq K] (a : Fin n → Fin n)
    (A : (j : Fin n) → Fin t → Hash (bucketCard a j)) (keys : Vector K n)
    (encode : K → Option (Fin n)) (x : K) :
    ((buildIndexed a A).lookupKey keys encode x).2 ≤ 6 := by
  rw [Indexed.lookupKey]
  cases encode x <;> simp [buildIndexed_lookup, afterProbe, probe]

end CLRS.Chapter11.PerfectConstruction
