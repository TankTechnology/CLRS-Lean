import CLRSLean.FourthEdition.Chapter_04.MatrixExecution.Basic
import CLRSLean.FourthEdition.Chapter_04.Section_04_2_Strassen_Algorithm.PaddedExecution
import CLRSLean.FourthEdition.Chapter_26.Section_26_2_4_Algorithms.S1_CostModel

/-!
# Seven parallel products

Each elementwise operation forks on four quadrants. The ten input operations
and eight output operations run in the displayed order. Only the seven shared
recursive products run concurrently with each other. A fork/join costs one.
With this schedule every level of the product adds three fork levels and
eighteen traversals of span 2k + 1. Indexing and tuple formation are free.
-/
namespace CLRS.Chapter27.ParallelProduct

open CLRS.Chapter04 CLRS.Chapter04.MatrixExecution Costed

def combine (R : Type u) (op : R → R → R) :
    ∀ k, SqMat R k → SqMat R k → Costed (SqMat R k)
  | 0, x, y => ⟨op x y, 1, 1⟩
  | k+1, A, B =>
    let q := par4 (combine R op k (A 0 0) (B 0 0)) (combine R op k (A 0 1) (B 0 1))
      (combine R op k (A 1 0) (B 1 0)) (combine R op k (A 1 1) (B 1 1))
    q.map fun ((a,b),(c,d)) => !![a,b;c,d]

def blockWork : ℕ → ℕ
  | 0 => 1
  | k+1 => 4 * blockWork k + 3

lemma combine_spec (R : Type u) (op : R → R → R) (k : ℕ) (A B : SqMat R k) :
    combine R op k A B = ⟨(zipWithCost R op k A B).value, blockWork k, 2*k + 1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [combine, zipWithCost, blockWork, ih, Costed.map, par4, par, max_self]
    congr 1
    omega

def work : ℕ → ℕ
  | 0 => 1
  | k+1 => 7 * work k + 18 * blockWork k + 6

def span : ℕ → ℕ
  | 0 => 1
  | k+1 => span k + 18 * (2*k+1) + 3

def run (R : Type u) [Ring R] : ∀ k, SqMat R k → SqMat R k → Costed (SqMat R k)
  | 0, x, y => ⟨x * y, 1, 1⟩
  | k+1, A, B =>
    let t1 := combine R (· - ·) k (B 0 1) (B 1 1)
    let t2 := combine R (· + ·) k (A 0 0) (A 0 1)
    let t3 := combine R (· + ·) k (A 1 0) (A 1 1)
    let t4 := combine R (· - ·) k (B 1 0) (B 0 0)
    let t5 := combine R (· + ·) k (A 0 0) (A 1 1)
    let t6 := combine R (· + ·) k (B 0 0) (B 1 1)
    let t7 := combine R (· - ·) k (A 0 1) (A 1 1)
    let t8 := combine R (· + ·) k (B 1 0) (B 1 1)
    let t9 := combine R (· - ·) k (A 0 0) (A 1 0)
    let t10 := combine R (· + ·) k (B 0 0) (B 0 1)
    let jobs := par (par4
      (run R k (A 0 0) t1.value)
      (run R k t2.value (B 1 1))
      (run R k t3.value (B 0 0))
      (run R k (A 1 1) t4.value))
      (par (par (run R k t5.value t6.value) (run R k t7.value t8.value)) (run R k t9.value t10.value))
    let (((p1,p2),(p3,p4)),((p5,p6),p7)) := jobs.value
    let c11a := combine R (· + ·) k p5 p4
    let c11b := combine R (· - ·) k c11a.value p2
    let c11 := combine R (· + ·) k c11b.value p6
    let c12 := combine R (· + ·) k p1 p2
    let c21 := combine R (· + ·) k p3 p4
    let c22a := combine R (· + ·) k p5 p1
    let c22b := combine R (· - ·) k c22a.value p3
    let c22 := combine R (· - ·) k c22b.value p7
    ⟨!![c11.value, c12.value; c21.value, c22.value],
      t1.work + t2.work + t3.work + t4.work + t5.work +
      t6.work + t7.work + t8.work + t9.work + t10.work + jobs.work +
      c11a.work + c11b.work + c11.work + c12.work + c21.work + c22a.work + c22b.work + c22.work,
      t1.span + t2.span + t3.span + t4.span + t5.span +
      t6.span + t7.span + t8.span + t9.span + t10.span + jobs.span +
      c11a.span + c11b.span + c11.span + c12.span + c21.span + c22a.span + c22b.span + c22.span⟩

theorem run_eq (R : Type u) [Ring R] (k : ℕ) (A B : SqMat R k) :
    run R k A B = ⟨strassenRec R k A B, work k, span k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, combine_spec, addWithCost_value, subWithCost_value, ih, par4, par,
      work, span, strassenRec, max_self]
    congr 1 <;> omega

theorem spec (R : Type u) [Ring R] (k : ℕ) (A B : SqMat R k) :
    run R k A B = ⟨A * B, work k, span k⟩ := by
  rw [run_eq, strassenRec_correct]

/-- Pad once and crop once. Only the arithmetic kernel and its forks are
charged here. Even the empty square runs the zero-padded scalar kernel. -/
def padded {n : ℕ} {R : Type u} [Ring R] (A B : Matrix (Fin n) (Fin n) R) :=
  (run R _ (pad A) (pad B)).map (crop n)

theorem padded_spec {n : ℕ} {R : Type u} [Ring R] (A B : Matrix (Fin n) (Fin n) R) :
    padded A B = ⟨A * B, work (Nat.clog 2 n), span (Nat.clog 2 n)⟩ := by
  rw [padded, spec, Costed.map]
  simp only [crop_mul_pad]

end CLRS.Chapter27.ParallelProduct
