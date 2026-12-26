import StoppedTest
import ReducedMatrix

/-!
# The half-layer tail at the reduced propagation rate

An exponential weight with parameter two gives a radius condition
with slope 2d exp(2) + m + 4. This is smaller than 3(2d + m + 1)
at the reduced rate m in every positive dimension. The scalar
quarter test therefore works with either choice of radius.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem speedTheta_tilt_param (d ℓ : ℕ) (T a : ℝ) (hT : 0 ≤ T) (ha : 0 ≤ a) :
    Real.exp ((ℓ : ℝ)*a) * speedTheta d ℓ T ≤
      Real.exp (2 * (d : ℝ) * Real.exp a * T) := by
  calc
    _ ≤ speedTheta d ℓ (Real.exp a * T) := by
      unfold speedTheta
      rw [← tsum_mul_left]
      refine ((speedTheta_summable d ℓ T).mul_left _).tsum_le_tsum ?_
        (speedTheta_summable d ℓ _)
      intro n
      calc
        _ ≤ Real.exp (((ℓ+n : ℕ) : ℝ) * a) * speedTerm d (ℓ+n) T :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simp) ha))
            (speedTerm_nonneg _ _ T hT)
        _ = _ := by
          rw [Real.exp_natCast_mul]
          unfold speedTerm
          rw [← mul_div_assoc, ← mul_pow, mul_left_comm (Real.exp a)]
    _ ≤ speedTheta d 0 (Real.exp a * T) :=
      speedTheta_antitone d _ (by positivity) (Nat.zero_le ℓ)
    _ = _ := by
      rw [speedTheta_zero, ← mul_assoc]
      norm_num

theorem speedTheta_half_short (d R : ℕ) (m T : ℝ) (hT : 1 ≤ T)
    (hR : (2 * (d : ℝ) * Real.exp 2 + m + 4) * T ≤ (R : ℝ)) :
    speedTheta d (halfLayer R) T ≤ Real.exp (-(m+2)*T) := by
  have hr : (R : ℝ) ≤ 2 * ((halfLayer R : ℝ) + 1) := by
    exact_mod_cast (show R ≤ 2 * (halfLayer R + 1) by unfold halfLayer; omega)
  apply (mul_le_mul_iff_right₀ (Real.exp_pos ((halfLayer R : ℝ)*2))).mp
  refine (speedTheta_tilt_param d (halfLayer R) T 2
    (zero_le_one.trans hT) (by norm_num)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

private theorem exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h : Real.exp (1/6) ≤ 6/5 := by
    have he := Real.add_one_le_exp (-(1/6))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at he
    norm_num at he
    exact he
  calc
    Real.exp 2 = Real.exp ((↑(12 : ℕ) : ℝ) * (1/6)) := by norm_num
    _ = Real.exp (1/6) ^ 12 := Real.exp_natCast_mul _ _
    _ ≤ (6/5 : ℝ) ^ 12 := pow_le_pow_left₀ (Real.exp_pos _).le h _
    _ ≤ 9 := by norm_num

theorem reduced_slope_lt (d : ℕ) (H : ℝ) (hd : 0 < d) (hH : 0 ≤ H) :
    2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4 <
      3 * (2*(d : ℝ) + reducedRate d H + 1) := by
  unfold reducedRate
  push_cast
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith [mul_le_mul_of_nonneg_left exp_two_le_nine (by positivity : 0 ≤ (d : ℝ)),
    sq_nonneg ((d : ℝ) - 1)]

variable (d R : ℕ) (H T u : ℝ) (hd : 0 < d) (hH : 0 ≤ H) (hT : 1 ≤ T)
    (hR : 3 * (2*(d : ℝ) + reducedRate d H + 1) * T ≤ (R : ℝ))

include hd hH hT hR in
theorem speedTheta_half_reduced :
    speedTheta d (halfLayer R) T ≤ Real.exp (-(reducedRate d H+2)*T) :=
  speedTheta_half_short d R _ T hT ((mul_le_mul_of_nonneg_right
    (reduced_slope_lt d H hd hH).le (zero_le_one.trans hT)).trans hR)

include hH hT in
theorem reduced_core_path_bound
    (hshort : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ)) :
    boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) +
      boxVol d R * Real.exp (reducedRate d H*T) * speedTheta d (R-1) T ≤
    boxVol d (R-2) * u + boxVol d R * Real.exp (-T) := by
  have hhalf : Real.exp (-T) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp T]
  let m := reducedRate d H
  have ht : speedTheta d (halfLayer R) T ≤ (1/2) * Real.exp (-(m+1)*T) := by
    refine (speedTheta_half_short d R m T hT hshort).trans ?_
    rw [show -(m+2)*T = -T + -(m+1)*T by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
  refine (path_contribution_scaled d R m T (boxVol d R) (boxVol d (R-2)) u (1/2)
    (reducedRate_nonneg d H hH) (zero_le_one.trans hT) (boxVol_pos d R).le
    (boxVol_pos d _).le (by norm_num) ht).trans ?_
  have hw := boxVol_mono d (Nat.sub_le R 2)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

include hH hT in
theorem reduced_delta_quarter_short
    (hshort : (2 * (d : ℝ) * Real.exp 2 + reducedRate d H + 4) * T ≤ (R : ℝ))
    (α : ℝ) (hu : 0 ≤ u)
    (htest : boxVol d R * (u + Real.exp (-T) + 2 * Real.exp (-α*T)) ≤ 1/4) :
    boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) +
      boxVol d R * Real.exp (reducedRate d H*T) * speedTheta d (R-1) T +
      (boxVol d R + 1) * Real.exp (-α*T) ≤ 1/4 := by
  have hc := reduced_core_path_bound d R H T u hH hT hshort
  have hu' := mul_le_mul_of_nonneg_right (boxVol_mono d (Nat.sub_le R 2)) hu
  have hz := mul_le_mul_of_nonneg_right (boxVol_one_le d R) (Real.exp_pos (-α*T)).le
  linarith

include hd hH hT hR in
theorem reduced_delta_quarter (α : ℝ) (hu : 0 ≤ u)
    (htest : boxVol d R * (u + Real.exp (-T) + 2 * Real.exp (-α*T)) ≤ 1/4) :
    boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) +
      boxVol d R * Real.exp (reducedRate d H*T) * speedTheta d (R-1) T +
      (boxVol d R + 1) * Real.exp (-α*T) ≤ 1/4 :=
  reduced_delta_quarter_short d R H T u hH hT ((mul_le_mul_of_nonneg_right
    (reduced_slope_lt d H hd hH).le (zero_le_one.trans hT)).trans hR) α hu htest

end
end IsingStability.Stopped
