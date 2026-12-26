import PathContribution
import PropagationMatrix

/-!
# An exponential tilt for the half-radius tail

In the finite-size criterion the propagation rate is at least
`4 * (2*d+1)^2`. This lower bound absorbs both the cost of tilting the
exponential series by `exp 1` and the rounding of the inner radius.
The radius condition `R ≥ 3 * (2*d + m + 1) * T` alone suffices.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

/-- Weight every term of the tail by at least `exp ℓ`. -/
theorem speedTheta_tilt (d ℓ : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    Real.exp ℓ * speedTheta d ℓ T ≤ Real.exp (2 * (d : ℝ) * Real.exp 1 * T) := by
  calc
    _ ≤ speedTheta d ℓ (Real.exp 1 * T) := by
      unfold speedTheta
      rw [← tsum_mul_left]
      refine ((speedTheta_summable d ℓ T).mul_left _).tsum_le_tsum ?_
        (speedTheta_summable d ℓ _)
      intro n
      calc
        _ ≤ Real.exp (((ℓ+n : ℕ) : ℝ) * 1) * speedTerm d (ℓ+n) T :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by simp)) (speedTerm_nonneg _ _ T hT)
        _ = _ := by
          rw [Real.exp_natCast_mul]
          unfold speedTerm
          rw [← mul_div_assoc, ← mul_pow, mul_left_comm (Real.exp 1)]
    _ ≤ speedTheta d 0 (Real.exp 1 * T) :=
      speedTheta_antitone d _ (by positivity) (Nat.zero_le ℓ)
    _ = _ := by
      rw [speedTheta_zero, ← mul_assoc]
      norm_num

private theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hh : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
    norm_num at h
    exact h
  calc
    Real.exp 1 = Real.exp (1/2) * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
    _ ≤ 2 * 2 := mul_self_le_mul_self (Real.exp_pos _).le hh
    _ = 4 := by norm_num

theorem propRate_lower (d : ℕ) (κ H : ℝ) (hk : 0 ≤ κ) (hH : 0 ≤ H) :
    4 * (2 * (d : ℝ) + 1)^2 ≤ propRate d κ H := by
  unfold propRate
  push_cast
  exact (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ 2 * (2 + 2 * κ))
    (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem speedTheta_half_tilt (d R : ℕ) (m T : ℝ) (hm : 4 * (2 * (d : ℝ) + 1)^2 ≤ m)
    (hT : 1 ≤ T) (hR : 3 * (2 * (d : ℝ) + m + 1) * T ≤ (R : ℝ)) :
    speedTheta d (halfLayer R) T ≤ Real.exp (-(m+2)*T) := by
  have hr : (R : ℝ) ≤ 2 * ((halfLayer R : ℝ) + 1) := by
    exact_mod_cast (show R ≤ 2 * (halfLayer R + 1) by unfold halfLayer; omega)
  have hd : 0 ≤ (d : ℝ) := by positivity
  have hfac : 2 * (2 * (d : ℝ) * Real.exp 1 + (m+2)) + 2 ≤ 3 * (2*d + m + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left exp_one_le_four hd, sq_nonneg (d : ℝ)]
  have ht : 0 ≤ T := by linarith
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (halfLayer R))).mp
  refine (speedTheta_tilt d (halfLayer R) T ht).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hfac ht]

variable (d R : ℕ) (κ H T : ℝ)

theorem speedTheta_half_propRate (hk : 0 ≤ κ) (hH : 0 ≤ H) (hT : 1 ≤ T)
    (hR : 3 * (2 * (d : ℝ) + propRate d κ H + 1) * T ≤ (R : ℝ)) :
    speedTheta d (halfLayer R) T ≤ Real.exp (-(propRate d κ H + 1)*T) := by
  refine (speedTheta_half_tilt d R _ T (propRate_lower d κ H hk hH) hT hR).trans ?_
  exact Real.exp_le_exp.mpr (by linarith)

variable (V W u : ℝ)

theorem path_contribution_two (hk : 0 ≤ κ) (hH : 0 ≤ H) (hT : 1 ≤ T)
    (hR : 3 * (2 * (d : ℝ) + propRate d κ H + 1) * T ≤ (R : ℝ))
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hWV : W ≤ V) :
    W * (u + speedTheta d (halfLayer R) T) +
      V * Real.exp (propRate d κ H * T) * speedTheta d (R-1) T ≤
      W*u + 2*V*Real.exp (-T) := by
  have ht := speedTheta_half_propRate d R κ H T hk hH hT hR
  refine (path_contribution_scaled d R (propRate d κ H) T V W u 1
    (propRate_nonneg d κ H hk hH) (by linarith) hV hW zero_le_one (by simpa using ht)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- A further factor of two follows from `exp T ≥ 2` for `T ≥ 1`. -/
theorem path_contribution_one (hk : 0 ≤ κ) (hH : 0 ≤ H) (hT : 1 ≤ T)
    (hR : 3 * (2 * (d : ℝ) + propRate d κ H + 1) * T ≤ (R : ℝ))
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hWV : W ≤ V) :
    W * (u + speedTheta d (halfLayer R) T) +
      V * Real.exp (propRate d κ H * T) * speedTheta d (R-1) T ≤
      W*u + V*Real.exp (-T) := by
  have hhalf : Real.exp (-T) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp T]
  have ht : speedTheta d (halfLayer R) T ≤ (1/2) * Real.exp (-(propRate d κ H + 1)*T) := by
    refine (speedTheta_half_tilt d R _ T (propRate_lower d κ H hk hH) hT hR).trans ?_
    rw [show -(propRate d κ H + 2)*T = -T + -(propRate d κ H + 1)*T by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
  refine (path_contribution_scaled d R (propRate d κ H) T V W u (1/2)
    (propRate_nonneg d κ H hk hH) (by linarith) hV hW (by norm_num) ht).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

end
end IsingStability.Stopped
