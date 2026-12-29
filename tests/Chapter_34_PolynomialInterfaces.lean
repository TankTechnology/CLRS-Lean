import CLRSLean.Chapter_34.Section_34_3_NP_Completeness_And_Reducibility.Core

namespace CLRS.Chapter34

-- The paired machine input contains exactly one delimiter between certificate and word.
example (c x : List Bool) :
    (pairEncoding c x).length = c.length + 1 + x.length := by
  simp [pairEncoding, Nat.add_assoc]
  exact Nat.add_comm _ _

example (L M : Language Bool) (hL : L ∈ ClassP Bool) (hM : M ∈ ClassP Bool) :
    L ∪ M ∈ ClassNP Bool :=
  ClassP_subset_ClassNP (ClassP_union L M hL hM)

example (A B C : Language Bool)
    (hAB : PolyTimeReducible A B) (hBC : PolyTimeReducible B C) :
    ∃ f : List Bool → List Bool, PolyTimeComputable id id f ∧ (∀ x, x ∈ A ↔ f x ∈ C) :=
  PolyTimeReducible.trans hAB hBC

example (x : List Bool) : pairEncoding [] x = none :: x.map some := by
  simp [pairEncoding]

example (A B : Language Bool) (ha : A ∈ ClassP Bool) (hb : B ∈ ClassP Bool) :
    A ⊆ A ∪ B ∧ B ⊆ A ∪ B ∧ A ∪ B ∈ ClassP Bool :=
  ⟨Set.subset_union_left, Set.subset_union_right, ClassP_union A B ha hb⟩

example (A B C : Language Bool)
    (hAB : PolyTimeReducible A B) (hBC : PolyTimeReducible B C) :
    ∃ f : List Bool → List Bool, PolyTimeComputable id id f ∧
      (∀ x ∈ A, f x ∈ C) ∧ (∀ x, f x ∈ C → x ∈ A) := by
  obtain ⟨f, hp, he⟩ := PolyTimeReducible.trans hAB hBC
  exact ⟨f, hp, fun x => (he x).mp, fun x => (he x).mpr⟩

end CLRS.Chapter34
