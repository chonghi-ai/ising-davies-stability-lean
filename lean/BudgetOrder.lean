import SwitchBudget

/-!
# Strict gain from reducing a positive propagation rate

Apply the exponential tangent inequality at mT, once to nT and
once to zero. A weighted sum cancels the linear terms.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem expBudget_lt (m n T : ℝ) (hm : 0 < m) (hmn : m < n) (hT : 0 < T) :
    expBudget m T < expBudget n T := by
  rw [expBudget, expBudget, div_lt_div_iff₀ hm (hm.trans hmn)]
  have hp := mul_lt_mul_of_pos_right
    (Real.add_one_lt_exp (mul_pos (sub_pos.mpr hmn) hT).ne') (Real.exp_pos (m*T))
  rw [← Real.exp_add, show (n-m)*T + m*T = n*T by ring] at hp
  have hn := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(m*T))) (Real.exp_pos (m*T)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hn
  linarith only [mul_lt_mul_of_pos_left hp hm, mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hmn.le)]

theorem expBudget_le (m n T : ℝ) (hm : 0 < m) (hmn : m < n) (hT : 0 ≤ T) :
    expBudget m T ≤ expBudget n T := by
  rcases hT.eq_or_lt with rfl | ht
  · rw [expBudget_zero, expBudget_zero]
  · exact (expBudget_lt m n T hm hmn ht).le

end
end IsingStability.Stopped
