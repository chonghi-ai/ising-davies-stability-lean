import ExpColumns
import ReducedMatrix

/-!
# Monotonicity in the comparison matrix

All inequalities here are entrywise. Noncommutativity of the two
matrices is harmless when the powers are compared inductively.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

section Comparison

variable {V : Type} [Fintype V] [DecidableEq V] (M N : Matrix V V ℝ)
  (hM : ∀ i j, 0 ≤ M i j) (hMN : ∀ i j, M i j ≤ N i j)

include hM hMN in
theorem propPow_matrix_mono (n : ℕ) (i j : V) :
    (M ^ n) i j ≤ (N ^ n) i j := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ => mul_le_mul (hMN i k) (ih k)
      (propPow_nonneg M hM n k j) ((hM i k).trans (hMN i k))

include hM hMN in
theorem propExp_matrix_mono (t : ℝ) (ht : 0 ≤ t) (i j : V) :
    propExp M t i j ≤ propExp N t i j := by
  refine hasSum_le ?_ (propExp_hasSum M t i j) (propExp_hasSum N t i j)
  intro n
  exact mul_le_mul_of_nonneg_left (propPow_matrix_mono M N hM hMN n i j) (by positivity)

end Comparison

theorem reducedExp_le {d L : ℕ} {I : Type} [Fintype I]
    (κ : ℝ) (P : I → TorusSite d L → Prop) (w : I → ℝ)
    (hk : 0 ≤ κ) (hw : ∀ a, 0 ≤ w a) (t : ℝ) (ht : 0 ≤ t) (i j : TorusSite d L) :
    propExp (reducedMatrix P w) t i j ≤ propExp (propMatrix κ P w) t i j :=
  propExp_matrix_mono _ _ (reducedMatrix_nonneg P w hw)
    (reducedMatrix_le κ P w hk) t ht i j

end
end IsingStability.Stopped
