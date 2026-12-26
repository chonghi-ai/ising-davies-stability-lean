import SwitchBudget
import TaggedContinuous
import VolterraComparison

/-!
# Exponential budgets with and without dephasing

Keeping the dephasing factor in the convolution replaces the ordinary
exponential primitive by a smaller divided difference. The strict gain
at positive times follows from the tangent inequality for exp at zero.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def dampedBudget (α m T : ℝ) : ℝ :=
  (Real.exp (m*T) - Real.exp (-α*T))/(m+α)

theorem dampedBudget_zero (α m : ℝ) : dampedBudget α m 0 = 0 := by
  simp [dampedBudget]

theorem dampedBudget_nonneg (α m T : ℝ) (ha : 0 < α) (hm : 0 < m) (hT : 0 ≤ T) :
    0 ≤ dampedBudget α m T := by
  have h : -α * T ≤ m * T := mul_le_mul_of_nonneg_right (by linarith) hT
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (add_pos hm ha).le

theorem dampedBudget_lt (α m T : ℝ) (ha : 0 < α) (hm : 0 < m) (hT : 0 < T) :
    dampedBudget α m T < expBudget m T := by
  rw [dampedBudget, expBudget, div_lt_div_iff₀ (add_pos hm ha) hm]
  have hp := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_pos hm hT).ne') ha
  have hn := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-α*T)) hm.le
  linarith only [hp,hn]

theorem dampedBudget_le (α m T : ℝ) (ha : 0 < α) (hm : 0 < m) (hT : 0 ≤ T) :
    dampedBudget α m T ≤ expBudget m T := by
  rcases hT.eq_or_lt with rfl | ht
  · rw [dampedBudget_zero, expBudget_zero]
  · exact (dampedBudget_lt α m T ha hm ht).le

theorem expBudget_integral (m T : ℝ) (hm : 0 < m) (hT : 0 ≤ T) (q : ℝ) :
    HasTaggedIntegral T (fun s => Real.exp (m*s) * q) (expBudget m T * q) := by
  have hi := tagged_ftc (F := fun s => expBudget m s * q)
    (f := fun s => Real.exp (m*s) * q) hT
    (fun s => (expBudget_deriv m hm s).mul_const q) (by fun_prop)
  simpa only [expBudget_zero, zero_mul, sub_zero] using hi

theorem dampedBudget_integral (α m T : ℝ) (ha : 0 < α) (hm : 0 < m) (hT : 0 ≤ T) (q : ℝ) :
    HasTaggedIntegral T (fun s => Real.exp (-α*(T-s)) * (Real.exp (m*s) * q))
      (dampedBudget α m T * q) := by
  have he : dampedBudget α m T * q = expBudget (m+α) T * (Real.exp (-α*T) * q) := by
    unfold dampedBudget expBudget
    conv_rhs => rw [← mul_assoc, div_mul_eq_mul_div, sub_mul]
    rw [
      ← Real.exp_add, one_mul, show (m+α)*T + -α*T = m*T by ring]
  rw [he]
  apply (expBudget_integral _ T (add_pos hm ha) hT _).congr
  intro s _
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
    show (m+α)*s + -α*T = -α*(T-s) + m*s by ring]

end
end IsingStability.Stopped
