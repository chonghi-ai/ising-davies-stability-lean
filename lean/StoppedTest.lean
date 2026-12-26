import Lemma41
import TiltedTail

/-!
# Consequence for the scalar part of the finite-size test

The path estimates alone consume at most V_R exp(-T), at the original
radius. Other estimates needed for Theorem 5.1 are separate.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {d L : ℕ} (R : ℕ) (κ H T u : ℝ) (hk : 0 ≤ κ) (hH : 0 ≤ H) (hT : 1 ≤ T)
  (hR : 3 * (2 * (d : ℝ) + propRate d κ H + 1) * T ≤ (R : ℝ))

include hk hH hT hR in
theorem core_path_bound :
    boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) +
      boxVol d R * Real.exp (propRate d κ H*T) * speedTheta d (R-1) T ≤
    boxVol d (R-2) * u + boxVol d R * Real.exp (-T) :=
  path_contribution_one d R κ H T _ _ u hk hH hT hR (boxVol_pos d R).le
    (boxVol_pos d _).le (boxVol_mono d (Nat.sub_le R 2))

include hk hH hT hR in
theorem StoppedSumBounds.finite_size (F : CutFamily d L)
    (O : Block (Spin (TorusSite d L))) (o : TorusSite d L)
    (hs : StoppedSumBounds F R T u O o (propRate d κ H)) (hu : 0 ≤ u) :
    stoppedSum F R T O ≤
      (boxVol d (R-2) * u + boxVol d R * Real.exp (-T)) * totalQ O := by
  have hw := mul_nonneg (boxVol_pos d (R-2)).le
    (liveFactor_nonneg d R T u (zero_le_one.trans hT) hu)
  refine hs.core.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (totalX_le_totalQ O) hw) le_rfl).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (core_path_bound R κ H T u hk hH hT hR) (totalQ_nonneg O)

theorem boxVol_one_le (d R : ℕ) : 1 ≤ boxVol d R := by
  unfold boxVol
  exact_mod_cast (show 1 ≤ (2*R+1)^d by exact Nat.one_le_iff_ne_zero.mpr (by positivity))

include hk hH hT hR in
theorem stopped_delta_quarter (α : ℝ) (hu : 0 ≤ u)
    (htest : boxVol d R * (u + Real.exp (-T) + 2 * Real.exp (-α*T)) ≤ 1/4) :
    boxVol d (R-2) * (u + speedTheta d (halfLayer R) T) +
      boxVol d R * Real.exp (propRate d κ H*T) * speedTheta d (R-1) T +
      (boxVol d R + 1) * Real.exp (-α*T) ≤ 1/4 := by
  have hc := core_path_bound R κ H T u hk hH hT hR
  have hu' := mul_le_mul_of_nonneg_right (boxVol_mono d (Nat.sub_le R 2)) hu
  have hz := mul_le_mul_of_nonneg_right (boxVol_one_le d R) (Real.exp_pos (-α*T)).le
  linarith

end
end IsingStability.Stopped
