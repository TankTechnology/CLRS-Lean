import CLRSLean.FourthEdition.Chapter_10

open CLRS.Chapter10 CLRS.Chapter10.ArrayQueue

-- Two occupied slots across the wrap, with stale data at the tail.
private def wrapped : ArrayQueue Nat := ⟨fun i => if i = 2 then 6 else if i = 0 then 7 else 99,
  2, 1, 3⟩

private def requests : List (Request Nat) :=
  [.put 8, .get, .put 8, .get, .get, .get, .put 9, .get, .put 10, .put 11]

example :
    let out := trace step wrapped requests
    (out.1, out.2.contents) =
      ([.rejected, .value 6, .accepted, .value 7, .value 8, .rejected, .accepted,
        .value 9, .accepted, .accepted], [10, 11]) := by
  dsimp only
  rw [(CLRS.Chapter10.ArrayQueue.trace_correct (q := wrapped) (by decide) requests).2.2]
  decide

example : (trace step (ArrayQueue.empty 1 (fun _ => 7)) [.put 1, .get]).1 =
    [.rejected, .rejected] := by decide

example : (trace step (ArrayQueue.empty 0 (fun _ => 7)) [.put 1, .get]).1 =
    [.rejected, .rejected] := by decide
