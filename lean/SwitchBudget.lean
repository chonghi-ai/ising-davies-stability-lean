import ReducedMatrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Scalar budget for switching off the perturbation

The primitive is used only at strictly positive rates. Both column
bounds are strictly positive even at zero perturbation weight.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def expBudget (m t : ℝ) : ℝ := (Real.exp (m*t)-1)/m

theorem expBudget_zero (m : ℝ) : expBudget m 0 = 0 := by simp [expBudget]

theorem expBudget_deriv (m : ℝ) (hm : 0 < m) (t : ℝ) :
    HasDerivAt (expBudget m) (Real.exp (m*t)) t := by
  have h : HasDerivAt (fun s => Real.exp (m*s)) (Real.exp (m*t)*m) t := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm m] using
      (hasDerivAt_exp_smul_const m t)
  apply ((h.sub_const 1).div_const m).congr_deriv
  exact mul_div_cancel_right₀ _ hm.ne'

theorem expBudget_nonneg (m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    0 ≤ expBudget m t :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hm.le ht))) hm.le

theorem reducedRate_pos (d : ℕ) (H : ℝ) (hH : 0 ≤ H) : 0 < reducedRate d H := by
  unfold reducedRate
  positivity

theorem propRate_pos (d : ℕ) (κ H : ℝ) (hk : 0 ≤ κ) (hH : 0 ≤ H) :
    0 < propRate d κ H := (reducedRate_pos d H hH).trans (reducedRate_lt d κ H hk)

end
end IsingStability.Stopped
