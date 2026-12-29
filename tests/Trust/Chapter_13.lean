import CLRSLean.Audit.Axioms
import CLRSLean.FourthEdition.Chapter_13

/-! # Chapter 13 flagship trust surface -/

#check CLRS.Chapter13.RBTree.insert_correct
#check CLRS.Chapter13.RBTree.delete_correct
#check CLRS.Chapter13.RBTree.height_log_bound
#check CLRS.Chapter13.RBTree.insertCounted_erase
#check CLRS.Chapter13.RBTree.insertCounted_cost
#check CLRS.Chapter13.RBTree.insertCounted_correct
#check CLRS.Chapter13.RBTree.splitMinCounted_erase
#check CLRS.Chapter13.RBTree.joinCounted_erase
#check CLRS.Chapter13.RBTree.deleteCounted_erase
#check CLRS.Chapter13.RBTree.deleteCounted_cost_le_budget
#check CLRS.Chapter13.RBTree.deleteCounted_correct

#assert_axioms CLRS.Chapter13.RBTree.insert_correct
#assert_axioms CLRS.Chapter13.RBTree.delete_correct
#assert_axioms CLRS.Chapter13.RBTree.height_log_bound
#assert_axioms CLRS.Chapter13.RBTree.insertCounted_erase
#assert_axioms CLRS.Chapter13.RBTree.insertCounted_cost
#assert_axioms CLRS.Chapter13.RBTree.insertCounted_correct
#assert_axioms CLRS.Chapter13.RBTree.splitMinCounted_erase
#assert_axioms CLRS.Chapter13.RBTree.joinCounted_erase
#assert_axioms CLRS.Chapter13.RBTree.deleteCounted_erase
#assert_axioms CLRS.Chapter13.RBTree.deleteCounted_cost_le_budget
#assert_axioms CLRS.Chapter13.RBTree.deleteCounted_correct

example :
    CLRS.Chapter13.RBTree.InTree 3
      (CLRS.Chapter13.RBTree.insert 3 CLRS.Chapter13.RBTree.empty) := by
  simp [CLRS.Chapter13.RBTree.insert, CLRS.Chapter13.RBTree.insertFixup,
    CLRS.Chapter13.RBTree.repaintRoot, CLRS.Chapter13.RBTree.InTree]

#check CLRS.Chapter13.StoreReprAt.unique
#assert_axioms CLRS.Chapter13.StoreReprAt.unique
#check CLRS.Chapter13.Represents.tree_unique
#assert_axioms CLRS.Chapter13.Represents.tree_unique
#check CLRS.Chapter13.rotateLeftP_refines_root
#assert_axioms CLRS.Chapter13.rotateLeftP_refines_root
#check CLRS.Chapter13.rotateRightP_refines_root
#assert_axioms CLRS.Chapter13.rotateRightP_refines_root
#check CLRS.Chapter13.rotateLeftP_refines_context
#assert_axioms CLRS.Chapter13.rotateLeftP_refines_context
#check CLRS.Chapter13.rotateRightP_refines_context
#assert_axioms CLRS.Chapter13.rotateRightP_refines_context
#check CLRS.Chapter13.rotateLeftP_missing
#assert_axioms CLRS.Chapter13.rotateLeftP_missing
#check CLRS.Chapter13.rotateRightP_missing
#assert_axioms CLRS.Chapter13.rotateRightP_missing

open CLRS.Chapter13

example {s : RBStore} {p x F z G plug c A k d B m C}
    (hs : s.get RBStore.nil = none)
    (h : StoreReprAt s p x (.node c A k (.node d B m C)) F)
    (ctx : RotationContext s p x F RBStore.nil z G plug) :
    Represents (rotateLeftP s x).1 (plug (.node d (.node c A k B) m C)) :=
  CLRS.Chapter13.rotateLeftP_refines_context hs h ctx

open CLRS.Chapter13.RBTree in
example (x : Nat) {t : RBTree} (h : WellFormed t) :
    WellFormed (deleteCounted x t).result ∧
    (∀ q, InTree q (deleteCounted x t).result ↔ InTree q t ∧ q ≠ x) ∧
    (deleteCounted x t).cost ≤ 4 * Nat.log 2 (size t + 1) + 2 :=
  CLRS.Chapter13.RBTree.deleteCounted_correct x h

-- §13.1 Properties of red-black trees
example (t : RBTree) :
    t.RedBlackShape → t.height ≤ 2 * Nat.log 2 (t.size + 1) :=
  CLRS.Chapter13.RBTree.height_log_bound t

-- §13.3 Insertion
example (x : ℕ) {t : RBTree} :
    t.WellFormed →
      (RBTree.insertCounted x t).result.WellFormed ∧
        (∀ (q : ℕ),
            RBTree.InTree q (RBTree.insertCounted x t).result ↔
              q = x ∨ RBTree.InTree q t) ∧
          (RBTree.insertCounted x t).cost ≤ 4 * Nat.log 2 (t.size + 1) + 2 :=
  CLRS.Chapter13.RBTree.insertCounted_correct x

-- §13.1
#assert_axioms CLRS.Chapter13.RBTree.del_invariant
example :
    ∀ {x : ℕ} {t : CLRS.Chapter13.RBTree},
      t.RedRootedRB →
        (CLRS.Chapter13.RBTree.del x t).NoRedRed2 ∧
          (CLRS.Chapter13.RBTree.del x t).BalancedBlackHeight ∧
            (t.RootBlack →
                t ≠ CLRS.Chapter13.RBTree.empty →
                  (CLRS.Chapter13.RBTree.del x t).blackHeight + 1 = t.blackHeight) ∧
              (¬t.RootBlack →
                (CLRS.Chapter13.RBTree.del x t).blackHeight = t.blackHeight ∧
                  (CLRS.Chapter13.RBTree.del x t).NoRedRed) :=
  CLRS.Chapter13.RBTree.del_invariant

-- §13.1
#assert_axioms CLRS.Chapter13.RBTree.insertFixupLocal_leftRight_certificate
example :
    ∀ (q : ℕ) {a b c d : CLRS.Chapter13.RBTree} {w x y : ℕ},
      a.RedBlackShape →
        b.RedBlackShape →
          c.RedBlackShape →
            d.RedBlackShape →
              a.blackHeight = b.blackHeight →
                b.blackHeight = c.blackHeight →
                  c.blackHeight = d.blackHeight →
                    CLRS.Chapter13.RBTree.InsertFixupLocalCertificate q
                      (CLRS.Chapter13.RBTree.node CLRS.Chapter13.Color.black
                        (CLRS.Chapter13.RBTree.node CLRS.Chapter13.Color.red a w
                          (CLRS.Chapter13.RBTree.node CLRS.Chapter13.Color.red b x c))
                        y d)
                      (CLRS.Chapter13.RBTree.insertFixupLocal CLRS.Chapter13.RBTree.InsertFixupCase.leftRight
                        (CLRS.Chapter13.RBTree.node CLRS.Chapter13.Color.black
                          (CLRS.Chapter13.RBTree.node CLRS.Chapter13.Color.red a w
                            (CLRS.Chapter13.RBTree.node CLRS.Chapter13.Color.red b x c))
                          y d)) :=
  CLRS.Chapter13.RBTree.insertFixupLocal_leftRight_certificate

-- §13.2
example :
    ∀ {s : CLRS.Chapter13.RBStore} {p x : ℕ} {F : Finset ℕ} {z : ℕ} {G : Finset ℕ}
      {plug : CLRS.Chapter13.RBTree → CLRS.Chapter13.RBTree} {c : CLRS.Chapter13.Color}
      {A : CLRS.Chapter13.RBTree} {k : ℕ} {d : CLRS.Chapter13.Color} {B : CLRS.Chapter13.RBTree} {m : ℕ}
      {C : CLRS.Chapter13.RBTree},
      s.get CLRS.Chapter13.RBStore.nil = Option.none →
        CLRS.Chapter13.StoreReprAt s p x (CLRS.Chapter13.RBTree.node c (CLRS.Chapter13.RBTree.node d A m B) k C)
            F →
          CLRS.Chapter13.RotationContext s p x F CLRS.Chapter13.RBStore.nil z G plug →
            CLRS.Chapter13.Represents (CLRS.Chapter13.rotateRightP s x).1
              (plug (CLRS.Chapter13.RBTree.node d A m (CLRS.Chapter13.RBTree.node c B k C))) :=
  CLRS.Chapter13.rotateRightP_refines_context

-- §13.4
#assert_axioms CLRS.Chapter13.RBTree.keys_splitMin_cons
example :
    ∀ {t : CLRS.Chapter13.RBTree}, t ≠ CLRS.Chapter13.RBTree.empty → t.splitMin.1 :: t.splitMin.2.keys = t.keys :=
  CLRS.Chapter13.RBTree.keys_splitMin_cons

-- §13.2
#assert_axioms CLRS.Chapter13.RotationWrites.left_correct
example :
    ∀ {s : CLRS.Chapter13.RBStore} {p x : ℕ} {F : Finset ℕ} {z : ℕ} {G : Finset ℕ}
      {plug : CLRS.Chapter13.RBTree → CLRS.Chapter13.RBTree} {c : CLRS.Chapter13.Color}
      {A : CLRS.Chapter13.RBTree} {k : ℕ} {d : CLRS.Chapter13.Color} {B : CLRS.Chapter13.RBTree} {m : ℕ}
      {C : CLRS.Chapter13.RBTree},
      CLRS.Chapter13.StoreReprAt s p x (CLRS.Chapter13.RBTree.node c A k (CLRS.Chapter13.RBTree.node d B m C)) F →
        CLRS.Chapter13.RotationContext s p x F CLRS.Chapter13.RBStore.nil z G plug →
          CLRS.Chapter13.RotationWrites.replay s (CLRS.Chapter13.RotationWrites.left s x) =
              (CLRS.Chapter13.rotateLeftP s x).1 ∧
            (CLRS.Chapter13.RotationWrites.left s x).length = CLRS.Chapter13.RotationWrites.charge B :=
  CLRS.Chapter13.RotationWrites.left_correct

-- §13.2
#assert_axioms CLRS.Chapter13.RotationWrites.right_correct
example :
    ∀ {s : CLRS.Chapter13.RBStore} {p x : ℕ} {F : Finset ℕ} {z : ℕ} {G : Finset ℕ}
      {plug : CLRS.Chapter13.RBTree → CLRS.Chapter13.RBTree} {c : CLRS.Chapter13.Color}
      {A : CLRS.Chapter13.RBTree} {k : ℕ} {d : CLRS.Chapter13.Color} {B : CLRS.Chapter13.RBTree} {m : ℕ}
      {C : CLRS.Chapter13.RBTree},
      CLRS.Chapter13.StoreReprAt s p x (CLRS.Chapter13.RBTree.node c (CLRS.Chapter13.RBTree.node d A m B) k C) F →
        CLRS.Chapter13.RotationContext s p x F CLRS.Chapter13.RBStore.nil z G plug →
          CLRS.Chapter13.RotationWrites.replay s (CLRS.Chapter13.RotationWrites.right s x) =
              (CLRS.Chapter13.rotateRightP s x).1 ∧
            (CLRS.Chapter13.RotationWrites.right s x).length = CLRS.Chapter13.RotationWrites.charge B :=
  CLRS.Chapter13.RotationWrites.right_correct
