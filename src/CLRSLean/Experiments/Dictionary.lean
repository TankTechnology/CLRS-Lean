import CLRSLean.Experiments.Updates
import CLRSLean.Experiments.Replay

/-!
# A single trace for chained hashing, red-black trees and B-trees

Each event contains three independent answers and three independent charges.
Projection onto any one backend recovers exactly the reply and charge histories
from its standalone run. No charge units are converted between backends.
-/

namespace CLRS.Experiments.Dictionary

open Updates

structure Event where
  command : Command
  chainReply : Option Bool
  treeReply : Option Bool
  pageReply : Option Bool
  chainWork : Nat
  treeWork : Nat
  pageWork : Nat
  deriving Repr, DecidableEq

variable {m : Nat} (h : Nat → Fin m) (d : Nat)

private def loop (a : Chain.Table) (b : Chapter13.RBTree) (c : Chapter18.BTree) :
    List Command → List Event
  | [] => []
  | op :: ops =>
    let x := Chain.step h a op
    let y := RedBlack.step b op
    let z := Pages.step d c op
    ⟨op, x.reply, y.reply, z.reply, x.work, y.work, z.work⟩ ::
      loop x.state y.state z.state ops

/-- Start all three dictionaries empty and process each command once per backend. -/
def compare (ops : List Command) : List Event :=
  loop h d Chain.empty .empty (.node [] []) ops

private theorem projections (a : Chain.Table) (b : Chapter13.RBTree) (c : Chapter18.BTree)
    (ops : List Command) :
    let trace := loop h d a b c ops
    let x := run (Chain.step h) a ops
    let y := run RedBlack.step b ops
    let z := run (Pages.step d) c ops
    trace.map Event.command = ops ∧
    trace.map Event.chainReply = x.replies ∧ trace.map Event.treeReply = y.replies ∧
    trace.map Event.pageReply = z.replies ∧ trace.map Event.chainWork = x.charges ∧
    trace.map Event.treeWork = y.charges ∧ trace.map Event.pageWork = z.charges := by
  induction ops generalizing a b c with
  | nil => simp [loop, run]
  | cons op ops ih =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih (Chain.step h a op).state
      (RedBlack.step b op).state (Pages.step d c op).state
    simp only [loop, run, List.map_cons, h₀, h₁, h₂, h₃, h₄, h₅, h₆, and_self]

/-- Every command has one event. All three reply streams agree with the finite-set model. -/
theorem compare_correct (hd : 2 ≤ d) (ops : List Command) :
    let r := compare h d ops
    r.map Event.command = ops ∧
    r.map Event.chainReply = r.map Event.treeReply ∧
    r.map Event.treeReply = r.map Event.pageReply ∧
    r.map Event.treeReply = (interpret ∅ ops).2 := by
  obtain ⟨hc, hx, hy, hz, _⟩ := projections h d Chain.empty .empty (.node [] []) ops
  obtain ⟨hxy, hyz⟩ := same_replies h hd ops
  have hs := (run_correct RedBlack.step_correct RedBlack.empty_rep ops).2.1
  exact ⟨hc, hx.trans (hxy.trans hy.symm), hy.trans (hyz.trans hz.symm), hy.trans hs⟩

/-- The measured sums in the replay inherit the three standalone upper bounds. -/
theorem compare_bound (hd : 2 ≤ d) (ops : List Command) :
    let r := compare h d ops
    (r.map Event.treeWork).sum ≤ ops.length * (4 * Nat.log 2 (ops.length + 1) + 2) ∧
    2 * (r.map Event.chainWork).sum ≤ ops.length * (ops.length + 1) ∧
    (r.map Event.pageWork).sum ≤ ops.length * (8 * Chapter18.BTree.diskAccessBound d ops.length) := by
  obtain ⟨_, _, _, _, hx, hy, hz⟩ := projections h d Chain.empty .empty (.node [] []) ops
  dsimp only [compare]
  rw [hx, hy, hz]
  exact ⟨RedBlack.run_bound ops, Chain.run_bound h ops, Pages.run_bound hd ops⟩

end CLRS.Experiments.Dictionary

namespace CLRS.Experiments.Replay

open Updates

private def commandLabel : Command → String
  | .insert x => s!"Insert {x}"
  | .erase x => s!"Erase {x}"
  | .contains x => s!"Contains {x}?"

private def dictionaryFrame (e : Dictionary.Event) : Frame :=
  let answer := match e.treeReply with
    | none => ""
    | some true => " · present"
    | some false => " · absent"
  ⟨commandLabel e.command ++ answer,
    [s!"Hash {e.chainWork}", s!"Red-black {e.treeWork}", s!"B-tree {e.pageWork}"],
    "This command only. Each column uses its own unit of work."⟩

def dictionaryCase (name mode : String) (h : Nat → Fin 2) (ops : List Command) : Sample :=
  let r := Dictionary.compare h 2 ops
  let replies := r.filterMap fun e => e.treeReply.map fun b => if b then "yes" else "no"
  let n := ops.length
  let out := String.intercalate ", " replies
  ⟨name, s!"{mode} · degree 2 · {n} commands from empty",
    s!"Query results in order · {out}", r.map dictionaryFrame,
    upper (r.map Dictionary.Event.treeWork).sum (n * (4 * Nat.log 2 (n + 1) + 2))
      "red-black steps" "n(4 ⌊log₂(n + 1)⌋ + 2)" (Dictionary.compare_bound h 2 le_rfl ops).1⟩

def dictionary : Lab :=
  ⟨"dictionary", "Do three different dictionaries give the same answers?",
    "Every query agrees with a finite set. Compare hash bucket and cell accesses, red-black tree steps and B-tree page operations separately.",
    [dictionaryCase "All keys collide" "One shared bucket" (fun _ => 0)
      [.erase 99, .insert 4, .insert 2, .insert 6, .insert 8, .insert 4, .contains 4, .erase 4,
       .contains 4, .contains 8, .erase 6, .erase 2, .contains 8, .erase 8, .contains 8],
     dictionaryCase "Even and odd buckets" "Hash by parity" (fun x => ⟨x % 2, Nat.mod_lt _ (by decide)⟩)
      [.insert 2, .insert 1, .insert 4, .erase 6, .contains 2, .contains 6, .contains 1]]⟩

end CLRS.Experiments.Replay
