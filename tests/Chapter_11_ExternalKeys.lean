import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_11

open CLRS.Chapter11.ExternalKeys

#assert_axioms build_lookup
#assert_axioms build_space
#assert_axioms lookup_cost
#assert_axioms secondary_failure_probability
#assert_axioms fallback_probability
#assert_axioms expected_space
#assert_axioms build_hashes
#assert_axioms retry_charge

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private def trial : Seed 13 := (⟨3, by decide⟩, 0)
private def keys : List (ZMod 13) := [1,5]
private def tape := [identitySeed 13, trial]
private def table := build keys (identitySeed 13) (fun _ => tape)

example (x : ZMod 13) : (lookup table x).found = true ↔ x = 1 ∨ x = 5 := by
  simpa [table, keys] using build_lookup keys (identitySeed 13) (fun _ => tape) x (by decide)

example : passes keys (identitySeed 13) = false ∧ passes keys trial = true := by decide
example : table.hashes = 8 := by decide +kernel
example : lookup table 5 = ⟨true,2,2⟩ := by decide +kernel
example : index 4 trial 11 = index 4 trial 1 ∧ lookup table 11 = ⟨false,2,2⟩ := by
  decide +kernel
example : lookup table 12 = ⟨false,1,1⟩ := by decide +kernel
example : lookup (build [] (identitySeed 13) (fun _ => [])) 1 = ⟨false,0,0⟩ := by decide
example : (lookup (build keys (identitySeed 13) (fun _ => [])) 1).found = true :=
  (build_lookup _ _ _ _ (by decide)).mpr (by decide)

example : CLRS.Probability.fintypeExpect (fun t : Seed 13 =>
    ((build keys t (fun _ => tape)).space : ℝ)) ≤ 6 := by
  refine (expected_space keys (by decide) (fun _ _ => tape)).trans ?_
  norm_num [keys]

example : CLRS.Probability.fintypeExpect (fun t : Fin 3 → Seed 13 =>
    CLRS.Probability.indicator (∀ i, passes keys (t i) ≠ true)) ≤ 1 / 8 := by
  refine (fallback_probability keys (by decide) 3).trans ?_
  norm_num

#assert_axioms retry_exhausted
#assert_axioms retry_cost_tail

example : CLRS.Probability.fintypeExpect (fun t : Fin 3 → Seed 13 =>
    CLRS.Probability.indicator (6 < (retry keys (List.ofFn t)).2)) ≤ 1 / 8 := by
  refine (retry_cost_tail keys (by decide) (by decide) 3).trans ?_
  norm_num
