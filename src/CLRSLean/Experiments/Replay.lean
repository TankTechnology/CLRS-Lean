import CLRSLean.Experiments.Trace
import CLRSLean.Experiments.CatalogSelection
import CLRSLean.Experiments.CatalogSorting
import CLRSLean.Experiments.CatalogStack
import CLRSLean.FourthEdition.Chapter_06.Section_06_5_Priority_Queues.QueueTrace
import CLRSLean.FourthEdition.Chapter_07.Section_07_3_Randomized_Quicksort.IndexedQuicksort
import CLRSLean.FourthEdition.Chapter_14
import CLRSLean.FourthEdition.Chapter_15.Section_15_4_Offline_Caching.IndexedEviction
import CLRSLean.FourthEdition.Chapter_18.Section_18_1_B_Tree_Model.BinarySearch
import Lean.Data.Json

/-!
# From chapter executions to reader experiments

Each displayed numeric bound requires a proof for the count in the same
record. The chapter theorems justify the metrics. Display text and JSON
serialization are ordinary software tested by the reader suite.
-/

namespace CLRS.Experiments.Replay

open Lean (Json ToJson toJson)

structure Measurement where
  count : Nat
  limit : Nat
  unit : String
  formula : String
  exactCount : Bool
  evidence : if exactCount then count = limit else count ≤ limit

def upper (count limit : Nat) (unit formula : String) (h : count ≤ limit) : Measurement :=
  ⟨count, limit, unit, formula, false, h⟩

def exactWork (count limit : Nat) (unit formula : String) (h : count = limit) : Measurement :=
  ⟨count, limit, unit, formula, true, h⟩

instance : ToJson Measurement where
  toJson m := Json.mkObj [("count", toJson m.count), ("limit", toJson m.limit),
    ("unit", toJson m.unit), ("formula", toJson m.formula), ("exact", toJson m.exactCount)]

structure Frame where
  label : String
  cells : List String
  note : String
  deriving ToJson

structure Sample where
  name : String
  input : String
  output : String
  frames : List Frame
  metric : Measurement
  deriving ToJson

structure Lab where
  id : String
  question : String
  invariant : String
  cases : List Sample
  deriving ToJson

def nums (xs : List Nat) := xs.map toString
def values (xs : List Nat) := "[" ++ String.intercalate ", " (nums xs) ++ "]"
def answer (v : Option Nat) := (v.map toString).getD "No such rank"

open Chapter02 in
def insertion (name : String) (xs : List Nat) : Sample :=
  let r := InsertionTrace.run xs
  let fs := r.trace.zipIdx.map fun (e, i) =>
    Frame.mk s!"Insert {xs[i+1]?.getD 0}" (nums (InsertionTrace.run (xs.take (i+2))).output)
      s!"Key comparisons · {e.comparisons}   Shifts · {e.shifts}"
  let count := (r.trace.map InsertionTrace.Event.comparisons).sum
  ⟨name, values xs, values r.output, fs,
   upper count (xs.length * (xs.length - 1) / 2) "key comparisons" "n(n − 1) / 2" (by
    have h : 2 * count + xs.length ≤ xs.length * xs.length :=
      InsertionTrace.run_comparisons_le xs
    rw [Nat.mul_sub, Nat.mul_one]
    omega)⟩

open Chapter02 in
def merge (name : String) (xs : List Nat) : Sample :=
  let r := merges xs
  let fs := r.events.map fun ys =>
    Frame.mk s!"Merge {ys.length} keys" (nums ys) "Completed subarray in recursive return order"
  ⟨name, values xs, values r.result.value, fs,
    upper r.result.comparisons r.result.work "key comparisons" "leaves + merge writes"
      (by rw [merges_erase]; exact mergeSortWithCost_comparisons_le_work _)⟩

open Chapter06 in
def heap (name : String) (xs : List Nat) : Sample :=
  let r := Experiments.heapSort xs
  let fs := r.events.zipIdx.map fun (ys, i) =>
    Frame.mk (if i = 0 then "Build the max-heap" else s!"Extract maximum · {i}") (nums ys)
      s!"Active on the left · {ys.length - i}   Sorted on the right · {i}"
  ⟨name, values xs, values r.result.1, fs,
    upper r.result.2 (heapSortNLogNBound xs.length) "control steps" "n ⌊log₂ n⌋ + 5n"
      (by rw [heapSort_erase]; exact arrayHeapSortInPlaceWithCost_cost_le_log _)⟩

def schedule (varied : Bool) : Probability.Schedule :=
  fun k n hn => if varied then ⟨k % n, Nat.mod_lt k hn⟩ else ⟨0, hn⟩

def drawFrames (ds : List Draw) : List Frame :=
  ds.zipIdx.map fun (d, i) =>
    ⟨s!"Draw {i+1} from {d.arity} positions",
      (List.range d.arity).map (fun j => if j = d.offset then s!"[{j}]" else toString j),
      s!"Choose offset {d.offset} in the current subproblem. Offsets start at zero."⟩

open Chapter07.Indexed in
def quick (name : String) (xs : List Nat) (varied : Bool) : Sample :=
  let a := xs.toArray
  let r := recordDraws (schedule varied) 0 (program a.size a 0 a.size)
  let n := a.size
  ⟨name, values xs, s!"{values r.result.array.toList} · {r.result.swaps} swaps", drawFrames r.events,
    upper r.result.comparisons (n * (n-1) / 2) "key comparisons" "n(n − 1) / 2" (by
      have h : 2 * r.result.comparisons + n ≤ n * n := by
        unfold r
        rw [recordDraws_erase]
        exact (sort_correct (a := a) (lo := 0) (n := a.size) (schedule varied)
          (by simp)).comparisons
      rw [Nat.mul_sub, Nat.mul_one]
      omega)⟩

open Chapter08.CountingExecution in
def counting (name : String) (xs : List Nat) (k : Nat) (h : Chapter08.AllKeysLe id xs k) : Sample :=
  let r := execute k id xs
  let steps := (List.range (xs.length + 1)).map fun i =>
    let bs := (distribute id (xs.drop (xs.length - i)) (initializeBuckets (k+1)).1).buckets
    Frame.mk s!"Bucket sizes after {i} inputs" (nums (bs.toList.map List.length))
      "Scan from right to left. The first bucket holds key 0."
  ⟨name, s!"{values xs} · maximum key {k}", values r.output.toList,
    steps ++ [⟨"Emit buckets", nums r.output.toList, s!"{r.outputWrites} output writes"⟩],
    exactWork r.indexedWork (6*xs.length + 2*(k+1)) "indexed operations" "6n + 2(k + 1)"
      (execute_indexedWork _ _ _ h)⟩

open Chapter09.PositionSelect in
def randomSelect (name : String) (xs : List Nat) (k : Nat) (varied : Bool) : Sample :=
  let r := recordDraws (schedule varied) 0 (program xs.length k xs)
  ⟨name, s!"{values xs} · rank {k} (zero-based)",
    s!"{answer r.result.value} · {r.result.scanned} keys inspected", drawFrames r.events,
    upper r.result.comparisons (xs.length * (xs.length+1)) "binary comparisons" "n(n + 1) per schedule"
      (by rw [recordDraws_erase]; exact select_comparisons_le _ _ _)⟩

def selection (name : String) (xs : List Nat) (k : Nat) : Sample :=
  let r := selectLoop xs.length k xs
  let steps := r.events.map fun e =>
    Frame.mk s!"Pivot {answer e.pivot} · rank {e.rank}" (nums e.sizes)
      s!"Smaller, equal, larger · {e.tests} comparisons including pivot selection"
  ⟨name, s!"{values xs} · rank {k} (zero-based)", answer r.result.value, steps,
    upper r.result.comparisons (60 * xs.length) "binary comparisons" "60n"
      (by rw [selectLoop_erase]; exact Chapter09.MeasuredSelect.select_comparisons_le _ _)⟩

def sorting : List Lab := [
  ⟨"insertion-sort", "How many keys move when the next key arrives?",
    "After each insertion the prefix is sorted. A shift moves a larger key one position right.",
    [insertion "Mixed keys" [5,2,4,6,1,3], insertion "Already sorted" [1,2,3,4,5,6],
     insertion "Descending" [6,5,4,3,2,1]]⟩,
  ⟨"merge-sort", "Which two halves finish before their parent?",
    "Every merge preserves the keys and returns them in order. A singleton contributes one leaf.",
    [merge "Eight keys" [5,2,4,7,1,3,2,6], merge "Uneven split" [7,4,2,8,1]]⟩,
  ⟨"heap-sort", "Where does the next maximum belong?",
    "The active prefix is a max-heap. Each extraction grows the sorted suffix by one.",
    [heap "Incomplete last level" [1,8,5,4,7,3], heap "Repeated maxima" [9,2,9,1,5]]⟩,
  ⟨"quick-sort", "What changes when a recursive call draws a different pivot?",
    "Each draw picks a valid offset. The partition puts keys at most the pivot on the left. These are fixed schedules.",
    [quick "First offset" [1,2,3,4,5] false, quick "Vary the offset" [1,2,3,4,5] true,
      quick "All equal" [3,3,3,3] true]⟩,
  ⟨"counting-sort", "Which bucket grows next?",
    "Bucket i holds the occurrences of i in the processed suffix. Emitting buckets preserves ties.",
    [counting "Repeated keys" [2,0,2,1,3,1] 3 (by simp [Chapter08.AllKeysLe]),
      counting "Unused buckets" [3,0,3,0] 4 (by simp [Chapter08.AllKeysLe])]⟩,
  ⟨"randomized-select", "Can two schedules find the same rank at different costs?",
    "Only the selected strict side continues. The 8n expectation assumes fresh uniform draws and does not bound every schedule.",
    [randomSelect "First offset" [9,2,4,2,1] 1 false, randomSelect "Vary the offset" [9,2,4,2,1] 1 true]⟩,
  ⟨"select", "How much work goes into choosing the pivot?",
    "An equal block ends the search for every rank inside it. Counts include the recursive median computation.",
    [selection "52 increasing keys" (List.range 52) 51,
     selection "52 equal keys" (List.replicate 52 9) 17,
     selection "Rank outside the list" (List.range 52) 52,
     selection "Duplicate keys" [8,1,8,3,4] 1]⟩]

namespace Queue
open Chapter06.QueueTrace

def label : Command → String
  | .insert x => s!"Insert {x}"
  | .maximum => "Maximum"
  | .increase i x => s!"Increase index {i} to {x}"
  | .extract => "Extract maximum"
  | .delete i => s!"Delete index {i}"

def reply : Reply → String
  | .failed => "Rejected"
  | .changed => "Updated"
  | .key x => s!"Returned {x}"

def sample (name : String) (cs : List Command) : Sample :=
  let s : State := ⟨[],0⟩
  have valid : s.Valid :=
    ⟨le_rfl, fun hi _ => (Nat.not_lt_zero _ hi).elim, fun hi _ => (Nat.not_lt_zero _ hi).elim⟩
  let r := run s cs
  let fs := cs.zipWith (fun c t =>
    Frame.mk (label c) (nums t.result.after.active)
      s!"{reply t.result.reply} · frames up {t.up}, down {t.down}") r.steps
  ⟨name, String.intercalate " → " (cs.map label), values r.finalState.active, fs,
    upper (r.upFrames + r.downFrames) (allowance s cs) "heap repair frames"
      "sum of command allowances" (Chapter06.QueueTrace.run_correct valid cs).2.2⟩
end Queue

namespace Stack
open Chapter17.StackExecution

def label : Command Nat → String
  | .push x => s!"Push {x}"
  | .pop => "Pop"
  | .multiPop k => s!"Pop up to {k}"

def sample (name : String) (cs : List (Command Nat)) : Sample :=
  let r := execute [] cs
  let fs := (cs.zip r.outputs).zipIdx.map fun ((op, popped), i) =>
    Frame.mk (label op) (nums (execute [] (cs.take (i+1))).stack)
      s!"Removed {values popped} · top at the left"
  ⟨name, String.intercalate " → " (cs.map label), values r.stack, fs,
    upper r.work (3*cs.length) "commands and cell operations" "3 × commands"
      (execute_empty_work_le _)⟩
end Stack

namespace Tree
open Chapter18 Chapter18.BTree Chapter18.BTree.BinarySearch

def tree : BTree := node [5] [node [2] [], node [7] []]

theorem valid : WellFormed 2 tree := by
  simp [tree, WellFormed, Sorted, ChildBounded, Occupancy]
  constructor
  · intro i hi
    interval_cases i <;> simp [keysOf]
  · exact .internal _ _ _ (by simp [heightOf]) (.leaf _) (by simp [SameDepth.leaf])

def page (x : Nat) (ks : List Nat) (root : Bool) : Frame :=
  let p := probe x ks
  let outcome := if p.found then "Match" else if root then s!"Follow child {p.index}" else "Absent"
  ⟨if root then "Root" else "Leaf", nums ks, s!"{outcome} · comparisons {p.comparisons}"⟩

def sample (x : Nat) : Sample :=
  let r := execute x tree
  let p := probe x [5]
  let fs := page x [5] true :: (if p.found then [] else [page x (if p.index = 0 then [2] else [7]) false])
  have b := (Chapter18.BTree.BinarySearch.execute_correct le_rfl valid x).2.2.2.2
  ⟨s!"Search for {x}", s!"Root [5] · leaves [2], [7] · query {x}",
    (if r.found then "Found" else "Absent") ++ s!" · {r.pages} logical pages", fs,
    upper r.comparisons (r.pages * 3) "key comparisons" "3 × pages for degree 2" b⟩
end Tree

open Chapter15.LCSTabulation in
def lcs (name : String) (xs ys : List Nat) : Sample :=
  let r := lcsRows xs ys
  let fs := r.events.reverse.zipIdx.map fun (row,i) =>
    Frame.mk s!"Suffix {values (xs.drop (xs.length-i))}" (nums row)
      "One value for each suffix of the second input. The last cell is the empty suffix."
  ⟨name, s!"{values xs} and {values ys}", s!"Length {r.result.values.headD 0}", fs,
    exactWork r.result.cells ((xs.length+1)*(ys.length+1)) "table cells" "(m + 1)(n + 1)"
      (by rw [lcsRows_erase]; exact execute_cells _ _)⟩

open Chapter15.RodExecution in
def rod (name : String) (prices : List Nat) : Sample :=
  let n := prices.length
  let cost := fun k => prices[k-1]?.getD 0
  let r := execute cost n
  let fs := (List.range n).map fun i =>
    Frame.mk s!"Length {i+1}" (nums (r.array.toList.take (i+2)))
      s!"Best revenues for lengths 0 through {i+1} · first cuts tried {i+1}"
  ⟨name, s!"Prices for lengths 1…{n} · {values prices}", s!"Revenue {r.array[n]?.getD 0}", fs,
    exactWork r.candidates ((Finset.range (n+1)).sum fun j => j) "candidate visits" "1 + … + n"
      (execute_candidates _ _)⟩

open Caching.Belady.IndexedEviction in
def eviction (name : String) (xs : List Nat) : Sample :=
  let r := execute 2 xs
  let fs := (xs.zip r.states).zipIdx.map fun ((x, resident),i) =>
    let entries := xs.eraseDups.filter (fun y => decide (y ∈ resident))
    Frame.mk s!"Request {x}" (nums entries)
      s!"Resident pages after request {i+1} · capacity 2"
  ⟨name, values xs, s!"{r.result.misses} misses", fs,
    upper (r.preprocessOps + r.priorityOps) (5*xs.length) "index and priority operations"
      "5 × requests" (by
        obtain ⟨_, _, pre, work⟩ := Caching.Belady.IndexedEviction.execute_correct (k := 2) (by decide) xs
        unfold r
        omega)⟩

def structures : List Lab := [
  ⟨"priority-queue", "What happens when a command is invalid?",
    "Every accepted update preserves the max-heap. A rejected command leaves the active keys unchanged.",
    [Queue.sample "Mixed commands" [.insert 4,.insert 9,.insert 2,.increase 2 8,.maximum,.extract],
     Queue.sample "Rejected commands" [.extract,.insert 6,.insert 5,.increase 1 1,.delete 3,.maximum]]⟩,
  ⟨"stack", "What does a very large multipop actually cost?",
    "Starting empty, the total number of cells removed cannot exceed the number pushed.",
    [Stack.sample "Drain the stack" [.push 5,.push 2,.push 9,.multiPop 100],
     Stack.sample "Interleaved" [.pop,.push 7,.push 8,.multiPop 1,.push 9,.pop]]⟩,
  ⟨"btree-search", "Do two paths of equal depth require the same number of comparisons?",
    "A binary probe finds the first greater separator. On a miss its position identifies the only possible child.",
    [Tree.sample 2, Tree.sample 7, Tree.sample 1, Tree.sample 5]⟩,
  ⟨"lcs", "How can one stored row give the optimal subsequence length?",
    "Each cell stores the LCS length of two suffixes. Read the first cell of the last computed row.",
    [lcs "A tie" [1,2,3,4] [2,4,3], lcs "No match" [1,1,1] [2,2], lcs "Empty input" [] [1,2,3]]⟩,
  ⟨"rod-cutting", "When is the whole rod worth less than its pieces?",
    "Each entry maximizes revenue over all first cuts using optimal revenues at smaller lengths.",
    [rod "Mixed prices" [1,5,8,9,10,17,17,20], rod "Constant prices" [3,3,3,3]]⟩,
  ⟨"offline-cache", "Which resident should leave on a full miss?",
    "The backward index reveals the next request. Evicting a page used farthest in the future minimizes misses.",
    [eviction "A repeated request" [8,3,8,1], eviction "Look ahead" [1,2,3,1,2,3,1]]⟩]

end CLRS.Experiments.Replay
