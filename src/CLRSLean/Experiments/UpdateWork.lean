import CLRSLean.Experiments.UpdateWork.RedBlack
import CLRSLean.Experiments.UpdateWork.Pages

/-!
# Construction and repair costs of mixed update streams

Red-black updates expose constructor counts. The B-tree backend exposes an
event sequence for each command. The same histories retain their original
replies and charge bounds. The additional observations separate repairs
from descents, queries and duplicate checks.
-/

namespace CLRS.Experiments.Updates

namespace RedBlack

open Chapter13 RBTree

/-- Erasing the counter refinement gives the same final tree and replies on every
stream. The aggregate bound also applies to arbitrary initial trees. -/
theorem constructor_bound (t : RBTree) (cs : List Command) :
    let built := run buildStep t cs
    let old := run step t cs
    built.state = old.state ∧ built.replies = old.replies ∧
    built.charges.sum ≤ 3 * old.charges.sum := by
  induction cs generalizing t with
  | nil => exact ⟨rfl,rfl,by simp [run]⟩
  | cons c cs ih =>
    obtain ⟨hs,hr,hc⟩ := buildStep_spec t c
    obtain ⟨hs',hr',hc'⟩ := ih (step t c).state
    simp only [run,hs,hr,hs',hr',List.sum_cons,Nat.mul_add]
    exact ⟨trivial,trivial,Nat.add_le_add hc hc'⟩

/-- A bound on all constructor calls in terms of the command count alone. -/
theorem constructor_log (cs : List Command) :
    (run buildStep .empty cs).charges.sum ≤
      3 * (cs.length * (4 * Nat.log 2 (cs.length + 1) + 2)) :=
  (constructor_bound .empty cs).2.2.trans (Nat.mul_le_mul_left _ (run_bound cs))

end RedBlack

namespace Pages

open Chapter18 BTree

/-- Include the duplicate check, any root split, and the root contraction write. -/
def actions (d : ℕ) (t : BTree) : Command → List Action
  | .contains x => [.search (BinarySearch.execute x t).pages]
  | .insert x =>
    let q := BinarySearch.execute x t
    .search q.pages :: (if q.found then []
      else if rootKeyCount t = 2 * d - 1 then .splitRoot :: insertEvents d x (splitRoot d t)
      else .checkRoot :: insertEvents d x t)
  | .erase x =>
    let removed := PageIO.delete d x t
    .deleteRoot (PageIO.contractWrite removed.tree) :: deleteEvents d x t

/-- The sum of the three event counters is the chapter-backed dictionary charge. -/
theorem actions_spec (d : ℕ) (t : BTree) (c : Command) :
    (io (actions d t c)).total = (step d t c).work := by
  cases c with
  | contains x => simp [actions,io,Action.io,step,PageIO.Counts.total]
  | insert x =>
    simp only [step,actions,io,Action.io]
    split_ifs
    all_goals
      simp_all [io,Action.io,PageIO.insertRootIO,PageIO.frame,PageIO.Counts.total,insertEvents_spec]
      <;> omega
  | erase x =>
    simp only [step,actions,io,Action.io,deleteEvents_spec,PageIO.deleteRootIO,PageIO.frame]

/-- Count structural repairs separately from descents and ordinary leaf edits. -/
def Action.repair : Action → ℕ
  | .splitRoot | .split | .borrow _ | .merge _ | .replace _ _ => 1
  | .deleteRoot n => if n = 0 then 0 else 1
  | _ => 0

/-- A root contraction costs at least two operations, and all other
repair branches cost at least four. -/
theorem repairs_le (as : List Action) :
    2 * (as.map Action.repair).sum ≤ (io as).total := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have one : 2 * a.repair ≤ a.io.total := by
      cases a <;> simp [Action.repair,Action.io,PageIO.Counts.total,
        PageIO.splitCost,PageIO.borrowCost,PageIO.mergeCost] <;> (try split_ifs) <;> omega
    rw [List.map_cons,List.sum_cons,Nat.mul_add]
    refine (Nat.add_le_add one ih).trans ?_
    simp only [io, PageIO.Counts.total]
    omega

/-- The input of each command is the actual output tree of its predecessor. -/
def logActions (d : ℕ) (t : BTree) : List Command → List (List Action)
  | [] => []
  | c :: cs => actions d t c :: logActions d (step d t c).state cs

/-- Equality is per command, including queries and updates that leave the set unchanged. -/
theorem logActions_spec (d : ℕ) (t : BTree) (cs : List Command) :
    (logActions d t cs).map (fun as => (io as).total) = (run (step d) t cs).charges ∧
    2 * ((logActions d t cs).flatten.map Action.repair).sum ≤ (run (step d) t cs).charges.sum := by
  induction cs generalizing t with
  | nil => simp [run,logActions]
  | cons c cs ih =>
    obtain ⟨he,hb⟩ := ih (step d t c).state
    simp only [run,logActions,List.map_cons,List.flatten_cons,List.map_append,List.sum_append,
      List.sum_cons,he,actions_spec,Nat.mul_add]
    exact ⟨trivial,Nat.add_le_add ((repairs_le _).trans (actions_spec d t c).le) hb⟩

/-- The repair count on the executed history is bounded in terms of the
number of commands and the minimum degree. -/
theorem action_bound {d : ℕ} (hd : 2 ≤ d) (cs : List Command) :
    let as := logActions d (.node [] []) cs
    as.map (fun xs => (io xs).total) = (run (step d) (.node [] []) cs).charges ∧
    (as.flatten.map Action.repair).sum ≤ cs.length * (4 * diskAccessBound d cs.length) := by
  obtain ⟨he,hb⟩ := logActions_spec d (.node [] []) cs
  refine ⟨he,?_⟩
  have h := hb.trans (run_bound hd cs)
  rw [show cs.length * (8 * diskAccessBound d cs.length) =
    2 * (cs.length * (4 * diskAccessBound d cs.length)) by ring] at h
  omega

end Pages

end CLRS.Experiments.Updates
