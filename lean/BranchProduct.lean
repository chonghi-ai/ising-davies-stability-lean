import FiniteWords
import CommonBlock

/-!
# Chronological products along independent update words

An update acts on the state produced by the preceding letters. Averaging
uses the full product weights and never exchanges noncommuting letters.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Products
variable {Ω X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Ω → X →L[ℝ] X)

def branchProduct : {n : ℕ} → (Fin n → Ω) → X →L[ℝ] X
  | 0, _ => 1
  | n+1, a => branchProduct (n := n) (Fin.tail a) * A (a 0)

theorem branchProduct_zero (a : Fin 0 → Ω) : branchProduct A a = 1 := by
  rw [branchProduct]

theorem branchProduct_tail {n : ℕ} (a : Fin (n+1) → Ω) :
    branchProduct A a = branchProduct A (Fin.tail a) * A (a 0) := by
  rw [branchProduct]

theorem branchProduct_cons {n : ℕ} (t : Ω) (a : Fin n → Ω) :
    branchProduct A (Fin.cons t a) = branchProduct A a * A t := by
  rw [branchProduct, Fin.tail_cons, Fin.cons_zero]

theorem branchProduct_last {n : ℕ} (a : Fin (n+1) → Ω) :
    branchProduct A a = A (a (Fin.last n)) * branchProduct A (Fin.init a) := by
  induction n with
  | zero => rw [branchProduct_tail, branchProduct_zero, branchProduct_zero, one_mul, mul_one]; rfl
  | succ n ih =>
    rw [branchProduct_tail, ih, branchProduct_tail A (Fin.init a), mul_assoc]
    rfl

/-- Appending the last update gives Γ at the next step. -/
theorem branchProduct_snoc {n : ℕ} (a : Fin n → Ω) (t : Ω) :
    branchProduct A (Fin.snoc a t) = A t * branchProduct A a := by
  rw [branchProduct_last, Fin.snoc_last, Fin.init_snoc]

theorem branchProduct_mean [Fintype Ω] (w : Ω → ℝ) (B : Ω → X →L[ℝ] X) (n : ℕ) :
    (∑ a : Fin n → Ω, wordMass w a • branchProduct B a) = (∑ t, w t • B t)^n := by
  induction n with
  | zero => simp [wordMass, branchProduct_zero]
  | succ n ih =>
    rw [word_sum_succ w n (fun a => branchProduct B a), pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_smul_comm, ← ih, Finset.sum_mul]
    simp only [branchProduct_cons, smul_mul_assoc]

end Products

/-- The branch is positive and trace-nonincreasing for each realized word. -/
theorem branchProduct_valid {Ω I W : Type} [Fintype I] [Fintype W]
    (A : Ω → BVec I W →L[ℝ] BVec I W)
    (hA : ∀ t (y : I → Block W), (∀ i, psd (y i)) →
      (∀ i, psd (decodeB (A t (encodeB y)) i)) ∧
      (∑ i, matrixTrace W (decodeB (A t (encodeB y)) i)).re ≤ (∑ i, matrixTrace W (y i)).re)
    {n : ℕ} (a : Fin n → Ω) (y : I → Block W) (hy : ∀ i, psd (y i)) :
    (∀ i, psd (decodeB (branchProduct A a (encodeB y)) i)) ∧
    (∑ i, matrixTrace W (decodeB (branchProduct A a (encodeB y)) i)).re ≤
      (∑ i, matrixTrace W (y i)).re := by
  induction n generalizing y with
  | zero =>
    rw [branchProduct_zero]
    exact ⟨hy, le_rfl⟩
  | succ n ih =>
    obtain ⟨hp,ht⟩ := hA (a 0) y hy
    obtain ⟨hp',ht'⟩ := ih (Fin.tail a) _ hp
    rw [branchProduct, mul_apply_eq_comp]
    exact ⟨hp',ht'.trans ht⟩

end
end IsingStability.Stopped
