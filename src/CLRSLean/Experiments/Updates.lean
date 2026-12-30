import CLRSLean.FourthEdition.Chapter_11.Section_11_2_Chained_Hash_Tables
import CLRSLean.FourthEdition.Chapter_13.Section_13_4_Deletion.UpdateExecution
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.BinarySearch
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.PageIO

/-!
# One set interface for three data structures

A command stream can mix repeated insertions, absent deletions and queries.
The specification returns one reply per command. Its state is a finite set
with no ordering, coloring or storage assumptions. Each backend refines the
entire stream, preserves its own representation invariant and bounds the sum
of its measured charges. Counter units differ between implementations.
-/

namespace CLRS.Experiments.Updates

inductive Command where
  | insert (x : Nat)
  | erase (x : Nat)
  | contains (x : Nat)
  deriving Repr, DecidableEq

/-- Updates have no reply. A failed query returns a definite negative answer. -/
def model (s : Finset Nat) : Command → Finset Nat × Option Bool
  | .insert x => (insert x s, none)
  | .erase x => (s.erase x, none)
  | .contains x => (s, some (decide (x ∈ s)))

def interpret (s : Finset Nat) : List Command → Finset Nat × List (Option Bool)
  | [] => (s, [])
  | c :: cs =>
    let m := model s c
    let rest := interpret m.1 cs
    (rest.1, m.2 :: rest.2)

structure Step (α : Type) where
  state : α
  reply : Option Bool
  work : Nat

structure History (α : Type) where
  state : α
  replies : List (Option Bool)
  charges : List Nat

variable {α : Type}

def run (next : α → Command → Step α) (a : α) : List Command → History α
  | [] => ⟨a, [], []⟩
  | c :: cs =>
    let t := next a c
    let rest := run next t.state cs
    ⟨rest.state, t.reply :: rest.replies, t.work :: rest.charges⟩

/-- Sum a per-command bound in the state immediately preceding each command. -/
def budget (next : α → Command → Step α) (limit : α → Command → Nat)
    (a : α) : List Command → Nat
  | [] => 0
  | c :: cs => limit a c + budget next limit (next a c).state cs

def ValidStep (rep : α → Finset Nat → Prop) (next : α → Command → Step α)
    (limit : α → Command → Nat) : Prop :=
  ∀ {a s}, rep a s → ∀ c, rep (next a c).state (model s c).1 ∧
    (next a c).reply = (model s c).2 ∧ (next a c).work ≤ limit a c

/-- The same statement applied to a prefix verifies all intermediate states. -/
theorem run_correct {rep : α → Finset Nat → Prop} {next : α → Command → Step α}
    {limit : α → Command → Nat} (h : ValidStep rep next limit) {a s} (ha : rep a s)
    (cs : List Command) :
    let r := run next a cs
    rep r.state (interpret s cs).1 ∧ r.replies = (interpret s cs).2 ∧
    r.charges.length = cs.length ∧ r.charges.sum ≤ budget next limit a cs := by
  induction cs generalizing a s with
  | nil => exact ⟨ha, rfl, rfl, le_rfl⟩
  | cons c cs ih =>
    obtain ⟨ht, hr, hw⟩ := h ha c
    obtain ⟨hf, hrs, hl, hb⟩ := ih ht
    simp only [run, interpret, budget, List.length_cons, List.sum_cons]
    exact ⟨hf, congrArg₂ List.cons hr hrs, congrArg Nat.succ hl, Nat.add_le_add hw hb⟩

namespace Chain
open Chapter11

variable {m : Nat} (h : Nat → Fin m)

abbrev Table := ChainedHashTable Nat

/-- Physical duplicates are allowed. Every occurrence lives in its own bucket. -/
def Represents (t : Table) (s : Finset Nat) : Prop :=
  (∀ i x, x ∈ t i → (h x).val = i) ∧
  ∀ x, hashSearch (fun k => (h k).val) t x ↔ x ∈ s

def empty : Table := fun _ => []

theorem empty_rep : Represents h empty ∅ := by
  simp [Represents, empty, hashSearch]

/-- Erasing removes every matching occurrence and counts every visited cell. -/
def remove (x : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | y :: ys =>
    let r := remove x ys
    (if y == x then r.1 else y :: r.1, 1 + r.2)

private theorem remove_spec (x : Nat) (xs : List Nat) :
    (remove x xs).1 = xs.filter (· != x) ∧ (remove x xs).2 = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons y ys ih =>
    by_cases hxy : y = x <;> simp [remove, hxy, ih, Nat.add_comm]

def probe (x : Nat) : List Nat → Bool × Nat
  | [] => (false, 0)
  | y :: ys =>
    if x = y then (true, 1)
    else
      let r := probe x ys
      (r.1, 1 + r.2)

private theorem probe_spec (x : Nat) (xs : List Nat) :
    ((probe x xs).1 = true ↔ x ∈ xs) ∧ (probe x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [probe]
  | cons y ys ih =>
    by_cases hxy : x = y <;> simp [probe, hxy, ih.1]
    omega

/-- One bucket access per command and one charge per equality test. -/
def step (t : Table) : Command → Step Table
  | .insert x => ⟨hashInsert (fun k => (h k).val) x t, none, 1⟩
  | .erase x =>
    let i := (h x).val
    let r := remove x (t i)
    ⟨Function.update t i r.1, none, 1 + r.2⟩
  | .contains x =>
    let r := probe x (t (h x).val)
    ⟨t, some r.1, 1 + r.2⟩

def limit (t : Table) : Command → Nat
  | .insert _ => 1
  | .erase x | .contains x => 1 + (t (h x).val).length

theorem step_correct : ValidStep (Represents h) (step h) (limit h) := by
  intro t s ht c
  cases c with
  | insert x =>
    refine ⟨⟨?_, ?_⟩, rfl, le_rfl⟩
    · intro i y hy
      simp only [step, Chapter11.hashInsert] at hy
      split at hy
      · rename_i hi
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hi.symm
        · exact ht.1 _ _ hy
      · exact ht.1 _ _ hy
    · intro y
      simp only [step, model, hashSearch_hashInsert_iff, ht.2, Finset.mem_insert]
  | erase x =>
    have eq : (step h t (.erase x)).state = hashDelete (fun k => (h k).val) x t := by
      funext i
      simp [step, Function.update_apply, (remove_spec x _).1, hashDelete]
      split <;> simp_all
    refine ⟨?_, rfl, ?_⟩
    · rw [eq]
      constructor
      · intro i y hy
        simp only [hashDelete] at hy
        split at hy
        · exact ht.1 _ _ (List.mem_filter.mp hy).1
        · exact ht.1 _ _ hy
      · intro y
        simp only [model, hashSearch_hashDelete_iff, ht.2, Finset.mem_erase]
    · simp [step, limit, (remove_spec x _).2]
  | contains x =>
    have hp := probe_spec x (t (h x).val)
    refine ⟨ht, congrArg some (Bool.eq_iff_iff.mpr ?_), Nat.add_le_add_left hp.2 1⟩
    exact hp.1.trans ((ht.2 x).trans decide_eq_true_iff.symm)

end Chain

namespace RedBlack
open Chapter13 RBTree

def Represents (t : RBTree) (s : Finset Nat) : Prop :=
  WellFormed t ∧ ∀ x, InTree x t ↔ x ∈ s

theorem empty_rep : Represents .empty ∅ :=
  ⟨wellFormed_empty, by simp [InTree]⟩

/-- One charge per visited internal node, regardless of which branch is taken. -/
def probe (x : Nat) : RBTree → Bool × Nat
  | .empty => (false, 0)
  | .node _ l k r =>
    if x = k then (true, 1)
    else
      let z := if x < k then probe x l else probe x r
      (z.1, 1 + z.2)

theorem probe_correct (x : Nat) {t : RBTree} (ht : BST t) :
    ((probe x t).1 = true ↔ InTree x t) ∧ (probe x t).2 ≤ height t := by
  induction t with
  | empty => simp [probe, InTree, height]
  | node c l k r il ir =>
    obtain ⟨hl, hr, left, right⟩ := ht
    have a := il hl
    have b := ir hr
    rw [probe, InTree, height]
    split
    · rename_i eq
      simp [eq]
    · rename_i ne
      split
      · rename_i lt
        have hn : ¬ InTree x r := fun hx => lt.asymm (right x hx)
        simp only [ne, hn, false_or, or_false]
        exact ⟨a.1, Nat.add_le_add_left (a.2.trans (le_max_left _ _)) _⟩
      · rename_i ge
        have hn : ¬ InTree x l := fun hx => ge (left x hx)
        simp only [ne, hn, false_or]
        exact ⟨b.1, Nat.add_le_add_left (b.2.trans (le_max_right _ _)) _⟩

def step (t : RBTree) : Command → Step RBTree
  | .insert x =>
    let r := insertCounted x t
    ⟨r.result, none, r.cost⟩
  | .erase x =>
    let r := deleteCounted x t
    ⟨r.result, none, r.cost⟩
  | .contains x =>
    let r := probe x t
    ⟨t, some r.1, r.2⟩

def limit (t : RBTree) : Command → Nat
  | .insert _ | .erase _ => 4 * Nat.log 2 (size t + 1) + 2
  | .contains _ => 2 * Nat.log 2 (size t + 1)

theorem step_correct : ValidStep Represents step limit := by
  intro t s ht c
  cases c with
  | insert x =>
    obtain ⟨hw, hm, hc⟩ := insertCounted_correct x ht.1
    exact ⟨⟨hw, fun y => by simp only [step, model, hm, ht.2, Finset.mem_insert]⟩, rfl, hc⟩
  | erase x =>
    obtain ⟨hw, hm, hc⟩ := deleteCounted_correct x ht.1
    exact ⟨⟨hw, fun y => by simp only [step, model, hm, ht.2, Finset.mem_erase, and_comm]⟩, rfl, hc⟩
  | contains x =>
    have hp := probe_correct x ht.1.bst
    refine ⟨ht, congrArg some (Bool.eq_iff_iff.mpr ?_), hp.2.trans (height_log_bound _ ht.1.1)⟩
    exact hp.1.trans ((ht.2 x).trans decide_eq_true_iff.symm)

end RedBlack

namespace Pages
open Chapter18 BTree

variable (d : Nat)

def Represents (t : BTree) (s : Finset Nat) : Prop :=
  WellFormedUnique d t ∧ ∀ x, mem x t ↔ x ∈ s

theorem empty_rep (hd : 2 ≤ d) : Represents d (.node [] []) ∅ := by
  exact ⟨⟨wellFormed_empty d hd, by simp [UniqueKeys, keysOf]⟩, by simp [mem, keysOf]⟩

/-- Check membership before an insertion. The extra page reads implement set
semantics even though the underlying B-tree also admits duplicate keys. -/
def step (t : BTree) : Command → Step BTree
  | .insert x =>
    let q := BinarySearch.execute x t
    if q.found then ⟨t, none, q.pages⟩
    else
      let r := PageIO.insertRootIO d x t
      ⟨r.tree, none, q.pages + r.counts.total⟩
  | .erase x =>
    let r := PageIO.deleteRootIO d x t
    ⟨r.tree, none, r.counts.total⟩
  | .contains x =>
    let q := BinarySearch.execute x t
    ⟨t, some q.found, q.pages⟩

def limit (t : BTree) : Command → Nat
  | .insert _ => 6 * diskAccessBound d (totalKeys t) + 1
  | .erase _ => 8 * diskAccessBound d (totalKeys t)
  | .contains _ => diskAccessBound d (totalKeys t)

theorem step_correct (hd : 2 ≤ d) : ValidStep (Represents d) (step d) (limit d) := by
  intro t s ht c
  have probe (x : Nat) :
      ((BinarySearch.execute x t).found = true ↔ mem x t) ∧
      (BinarySearch.execute x t).pages ≤ diskAccessBound d (totalKeys t) := by
    obtain ⟨_, hm, _, hb, _⟩ := BinarySearch.execute_correct hd ht.1.1 x
    exact ⟨hm, hb.trans (by unfold diskAccessBound; omega)⟩
  cases c with
  | insert x =>
    obtain ⟨hm, hb⟩ := probe x
    simp only [step, limit, model]
    split
    · rename_i hy
      have hx := (ht.2 x).mp (hm.mp hy)
      exact ⟨by simpa only [Finset.insert_eq_of_mem hx] using ht, rfl, by dsimp only; omega⟩
    · rename_i hn
      obtain ⟨hp, _, hc⟩ := PageIO.insertRootIO_correct d x hd ht.1.1
      refine ⟨⟨?_, ?_⟩, rfl, by dsimp only; omega⟩
      · rw [(PageIO.insertRootIO_spec d x t).1]
        exact insertRoot_wellFormedUnique d x hd ht.1 (mt hm.mpr hn)
      · intro y
        unfold mem
        rw [hp.mem_iff, List.mem_append, List.mem_singleton, Finset.mem_insert]
        exact or_comm.trans (or_congr Iff.rfl (ht.2 y))
  | erase x =>
    obtain ⟨_, hw, hc⟩ := PageIO.deleteRootIO_correct d x hd ht.1
    refine ⟨⟨hw, ?_⟩, rfl, hc⟩
    intro y
    simp only [step, model, PageIO.deleteRootIO_eq d x hd ht.1.1,
      composedDeleteRoot_mem_iff d x y hd ht.1, ht.2, Finset.mem_erase]
  | contains x =>
    obtain ⟨hm, hb⟩ := probe x
    exact ⟨ht, congrArg some (Bool.eq_iff_iff.mpr
      (hm.trans ((ht.2 x).trans decide_eq_true_iff.symm))), hb⟩

end Pages

/-- Every reply agrees, including after collisions, duplicate insertions and
deletions of keys that were never present. No distributional assumption is
needed for the hash function. -/
theorem same_replies {m d : Nat} (h : Nat → Fin m) (hd : 2 ≤ d) (cs : List Command) :
    (run (Chain.step h) Chain.empty cs).replies = (run RedBlack.step .empty cs).replies ∧
    (run RedBlack.step .empty cs).replies = (run (Pages.step d) (.node [] []) cs).replies := by
  have a := (run_correct (Chain.step_correct h) (Chain.empty_rep h) cs).2.1
  have b := (run_correct RedBlack.step_correct RedBlack.empty_rep cs).2.1
  have c := (run_correct (Pages.step_correct d hd) (Pages.empty_rep d hd) cs).2.1
  exact ⟨a.trans b.symm, b.trans c.symm⟩

/-! ## Bounds that depend only on the number of commands -/

private theorem card_model_le (s : Finset Nat) (c : Command) :
    (model s c).1.card ≤ s.card + 1 := by
  cases c with
  | insert x => exact Finset.card_insert_le x s
  | erase x => exact Finset.card_erase_le.trans (Nat.le_succ _)
  | contains _ => exact Nat.le_succ _

private theorem work_le {rep : α → Finset Nat → Prop} {next : α → Command → Step α}
    {limit : α → Command → Nat} (h : ValidStep rep next limit) (n bound : Nat)
    (hb : ∀ {a s}, rep a s → s.card ≤ n → ∀ c, limit a c ≤ bound)
    {a s} (ha : rep a s) (cs : List Command) (hn : s.card + cs.length ≤ n) :
    (run next a cs).charges.sum ≤ cs.length * bound := by
  induction cs generalizing a s with
  | nil => simp [run]
  | cons c cs ih =>
    obtain ⟨ht, _, hw⟩ := h ha c
    simp only [List.length_cons] at hn
    have b := hw.trans (hb ha (by omega) c)
    have t := ih ht (by have := card_model_le s c; omega)
    simp only [run, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

namespace RedBlack
open Chapter13 RBTree

private theorem size_card {t : RBTree} {s : Finset Nat} (h : Represents t s) :
    size t = s.card := by
  have he : (keys t).toFinset = s := by
    ext x
    rw [List.mem_toFinset, ← keys_mem, h.2]
  have hs : (keys t).Pairwise (· < ·) := (bst_iff_sorted t).mp h.1.bst
  rw [← he, List.toFinset_card_of_nodup hs.nodup]
  clear h he hs
  induction t with
  | empty => rfl
  | node c l k r il ir => simp [keys, size, il, ir]; omega

/-- Starting empty, no intermediate tree has more keys than commands. -/
theorem run_bound (cs : List Command) :
    (run step .empty cs).charges.sum ≤
      cs.length * (4 * Nat.log 2 (cs.length + 1) + 2) := by
  refine work_le step_correct cs.length _ ?_ empty_rep cs (by simp)
  intro t s ht h c
  have hl := Nat.log_mono_right (b := 2) (Nat.succ_le_succ ((size_card ht).le.trans h))
  simp only [Nat.succ_eq_add_one] at hl
  cases c <;> simp only [limit] <;> omega

end RedBlack

namespace Pages
open Chapter18 BTree

private theorem totalKeys_card {d : Nat} {t : BTree} {s : Finset Nat} (h : Represents d t s) :
    totalKeys t = s.card := by
  have he : (keysOf t).toFinset = s := by
    ext x
    rw [List.mem_toFinset]
    exact h.2 x
  rw [← he, List.toFinset_card_of_nodup h.1.2]
  rfl

/-- The page bound includes the duplicate check before every insertion. -/
theorem run_bound {d : Nat} (hd : 2 ≤ d) (cs : List Command) :
    (run (step d) (.node [] []) cs).charges.sum ≤
      cs.length * (8 * diskAccessBound d cs.length) := by
  refine work_le (step_correct d hd) cs.length _ ?_ (empty_rep d hd) cs (by simp)
  intro t s ht h c
  have hl := Nat.log_mono_right (b := d) (Nat.div_le_div_right (c := 2)
    (Nat.succ_le_succ ((totalKeys_card ht).le.trans h)))
  simp only [Nat.succ_eq_add_one] at hl
  cases c <;> simp only [limit, diskAccessBound] <;> omega

end Pages

namespace Chain

variable {m : Nat} (h : Nat → Fin m)

private theorem step_length (t : Table) (c : Command) (n : Nat)
    (ht : ∀ i, (t i).length ≤ n) :
    (step h t c).work ≤ n + 1 ∧ ∀ i, ((step h t c).state i).length ≤ n + 1 := by
  cases c with
  | insert x =>
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    intro i
    simp only [step, Chapter11.hashInsert]
    split
    · exact Nat.succ_le_succ (ht i)
    · exact (ht i).trans (Nat.le_succ _)
  | erase x =>
    constructor
    · simp only [step, (remove_spec x _).2]
      have := ht (h x).val
      omega
    · intro i
      simp only [step, Function.update_apply, (remove_spec x _).1]
      split
      · exact (List.length_filter_le _ _).trans ((ht _).trans (Nat.le_succ _))
      · exact (ht i).trans (Nat.le_succ _)
  | contains x =>
    have := (probe_spec x (t (h x).val)).2.trans (ht _)
    exact ⟨by simp only [step]; omega, fun i => (ht i).trans (Nat.le_succ _)⟩

private theorem run_work (cs : List Command) (n : Nat) (t : Table)
    (ht : ∀ i, (t i).length ≤ n) :
    2 * (run (step h) t cs).charges.sum ≤ cs.length * (2*n + cs.length + 1) := by
  induction cs generalizing n t with
  | nil => simp [run]
  | cons c cs ih =>
    obtain ⟨b, ht'⟩ := step_length h t c n ht
    have t' := ih (n+1) _ ht'
    simp only [run, List.sum_cons, List.length_cons]
    nlinarith

/-- Even if all keys collide and duplicate insertions accumulate, the i-th
command from empty accesses one bucket and visits at most i − 1 cells. -/
theorem run_bound (cs : List Command) :
    2 * (run (step h) empty cs).charges.sum ≤ cs.length * (cs.length + 1) := by
  simpa using run_work h cs 0 empty (fun _ => le_rfl)

end Chain

end CLRS.Experiments.Updates
