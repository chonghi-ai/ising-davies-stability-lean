import PropagationMatrix

/-!
# A reduced common propagation matrix

After the terms commuting with both Pauli conjugations have been
removed, the remaining Davies contribution has unit weight per
neighbourhood. The perturbation part still counts the entire original
list, even when some of the supports have been deleted.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def reducedRate (d : ℕ) (H : ℝ) : ℝ :=
  2 * ((2*d+1 : ℕ) : ℝ)^2 + 2 * H

theorem reducedRate_nonneg (d : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    0 ≤ reducedRate d H := by
  unfold reducedRate
  positivity

theorem reducedRate_lt (d : ℕ) (κ H : ℝ) (hk : 0 ≤ κ) :
    reducedRate d H < propRate d κ H := by
  unfold reducedRate propRate
  exact add_lt_add_left (mul_lt_mul_of_pos_right (by linarith) (by positivity)) _

variable {d L : ℕ} {I : Type} [Fintype I] (P : I → TorusSite d L → Prop) (w : I → ℝ)

def reducedMatrix : Matrix (TorusSite d L) (TorusSite d L) ℝ :=
  Matrix.of fun i j => 2 * pairLoad (fun a k => k ∈ closedNbr a) (fun _ => 1) i j +
    2 * pairLoad P w i j

theorem reducedMatrix_nonneg (hw : ∀ a, 0 ≤ w a) (i j : TorusSite d L) :
    0 ≤ reducedMatrix P w i j := by
  rw [reducedMatrix, Matrix.of_apply]
  exact add_nonneg
    (mul_nonneg (by norm_num) (pairLoad_nonneg _ _ (fun _ => zero_le_one) _ _))
    (mul_nonneg (by norm_num) (pairLoad_nonneg P w hw i j))

theorem reducedMatrix_column_eq (hL : 3 ≤ L) (j : TorusSite d L) :
    ∑ i, reducedMatrix P w i j = reducedRate d (siteLoad P w j) := by
  simp only [reducedMatrix, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    closedNbr_column hL, pairLoad_column, reducedRate]

theorem reducedMatrix_column (hL : 3 ≤ L) (P : I → TorusSite d L → Prop)
    (w : I → ℝ) (H : ℝ) (hb : WeightBound P w H) (j : TorusSite d L) :
    ∑ i, reducedMatrix P w i j ≤ reducedRate d H := by
  rw [reducedMatrix_column_eq P w hL, reducedRate, reducedRate]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb j) (by norm_num))

theorem reducedMatrix_le (κ : ℝ) (P : I → TorusSite d L → Prop) (w : I → ℝ)
    (hk : 0 ≤ κ) (i j : TorusSite d L) :
    reducedMatrix P w i j ≤ propMatrix κ P w i j := by
  rw [reducedMatrix, propMatrix, Matrix.of_apply, Matrix.of_apply]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith)
    (pairLoad_nonneg _ _ (fun _ => zero_le_one) _ _)) le_rfl

theorem reducedMatrix_column_lt (hL : 3 ≤ L) (κ : ℝ) (P : I → TorusSite d L → Prop)
    (w : I → ℝ) (hk : 0 ≤ κ) (j : TorusSite d L) :
    ∑ i, reducedMatrix P w i j < ∑ i, propMatrix κ P w i j := by
  rw [reducedMatrix_column_eq P w hL, propMatrix_column_eq κ P w hL]
  exact reducedRate_lt d κ _ hk

end
end IsingStability.Stopped
