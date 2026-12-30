import CLRSLean.Experiments.Graph.Base

/-!
# Faithful conversion of input lists to finite graphs

An accepted edge list can be recovered in order from the representations
consumed by the shortest-path algorithms. In particular
the default price for a failed lookup cannot replace the weight of a real
input arc.
-/

namespace CLRS.Experiments.Graph

variable {n : Nat}

private def endpoint (n : Nat) (e : Edge) : Option (Fin n × Fin n) :=
  if h : e.1 < n ∧ e.2.1 < n then some (⟨e.1,h.1⟩,⟨e.2.1,h.2⟩) else none

private def key (e : Edge) := (e.1,e.2.1)
private def raw (p : Fin n × Fin n) := (p.1.val,p.2.val)

private theorem map_endpoints {es : List Edge} {ps : List (Fin n × Fin n)}
    (ok : es.mapM (endpoint n) = some ps) :
    ps.map raw = es.map key := by
  induction es generalizing ps with
  | nil => simp at ok; simp [ok.symm]
  | cons e es ih =>
    rw [List.mapM_cons] at ok
    cases h : endpoint n e with
    | none => simp [h] at ok
    | some p =>
      have hk : raw p = key e := by
        unfold endpoint at h
        split at h
        · cases h; rfl
        · contradiction
      cases ht : es.mapM (endpoint n) with
      | none => simp [h,ht] at ok
      | some tail => simp [h,ht] at ok; rw [← ok]; simp [hk, ih ht]

private theorem prices_correct (es : List Edge) (hn : (es.map key).Nodup)
    (u v : Nat) (w : Int) (he : (u,v,w) ∈ es) :
    (es.map (fun (a,b,c) => ((a,b),c))).lookup (u,v) = some w := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨a,b,c⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp he with h | h
    · cases h; simp
    · have hne : (u,v) ≠ (a,b) := fun eq =>
        hn.1 (List.mem_map.mpr ⟨_,h,eq⟩)
      rw [List.map_cons,List.lookup_cons]
      have hb : ((u,v) == (a,b)) = false := by simp [hne]
      simp only [hb]
      exact ih hn.2 h

def Network.input (g : Network (Fin n)) : List Edge :=
  g.edges.map fun (u,v) => (u.val,v.val,g.weight u v)

theorem parse_preserves {es : List Edge} {g : Network (Fin n)} (ok : parse n es = some g) :
    g.input = es ∧ g.edges.Nodup := by
  change (do
    let ps ← es.mapM (endpoint n)
    if ps.Nodup then
      let prices := es.map fun (u,v,w) => ((u,v),w)
      pure (Network.mk ps fun u v => (prices.lookup (u.val,v.val)).getD 0)
    else none) = some g at ok
  cases hp : es.mapM (endpoint n) with
  | none => simp [hp] at ok
  | some ps =>
    simp only [hp,Option.bind_eq_bind,Option.bind,Option.pure_def] at ok
    split at ok
    · next hn =>
      cases ok
      have hraw := map_endpoints hp
      have hkeys : (es.map key).Nodup := by
        rw [← hraw]
        exact hn.map (by intro a b h; simpa [raw,Fin.val_inj,Prod.ext_iff] using h)
      refine ⟨?_,hn⟩
      let prices := es.map fun (u,v,w) => ((u,v),w)
      let decode := fun p : Nat × Nat => (p.1,p.2,(prices.lookup p).getD 0)
      change ps.map (decode ∘ raw) = es
      rw [← List.map_map,hraw,List.map_map]
      suffices ∀ e ∈ es, (decode ∘ key) e = id e by
        simpa using List.map_congr_left this
      rintro ⟨u,v,w⟩ he
      simp only [Function.comp_apply, decode, key, prices, prices_correct es hkeys u v w he]
      rfl
    · contradiction

end CLRS.Experiments.Graph
