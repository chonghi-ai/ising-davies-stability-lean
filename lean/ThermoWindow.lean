import ThermoLimit
import TiltedTail

/-!
# A growing torus for the converse to Corollary 6.2

For any prescribed positive rate c the disagreement at time t can be
approximated to accuracy exp (-ct) on a torus of side at most linear
in t. A polynomial volume factor then costs an arbitrarily small
positive loss in the rate.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

def thermoSlope (d : ℕ) (c : ℝ) : ℝ := 2*(d:ℝ)*Real.exp 1 + c

theorem thermoSlope_pos (d : ℕ) (c : ℝ) (hc : 0 < c) : 0 < thermoSlope d c := by
  unfold thermoSlope
  positivity

theorem thermo_tail {d R : ℕ} (c t : ℝ) (ht : 0 ≤ t)
    (hR : thermoSlope d c * t ≤ (R:ℝ)) : speedTheta d R t ≤ Real.exp (-c*t) := by
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (R:ℝ))).mp
  refine (speedTheta_tilt d R t ht).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  unfold thermoSlope at hR
  linarith only [hR]

theorem thermo_window {d : ℕ} {J h β : ℝ} (hp : PairComparison d J h β)
    (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    ∃ b : ℕ, ∃ hb : 3 ≤ b, (b:ℝ) ≤ 2*thermoSlope d c*t + 7 ∧
      |uTorus d b hb J h β t - uInfinity d J h β t| ≤ Real.exp (-c*t) := by
  let m := thermoSlope d c
  let R := ⌈m*t⌉₊+1
  have hm := thermoSlope_pos d c hc
  have hR : m*t ≤ (R:ℝ) := by
    unfold R
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨2*R+3,by omega,?_,(uInfinity_theta hp t ht R (Nat.succ_pos _) _ le_rfl).trans
    (thermo_tail c t ht hR)⟩
  have hu := Nat.ceil_lt_add_one (mul_nonneg hm.le ht)
  unfold R m
  push_cast
  linarith only [hu]

theorem affine_exp_bound (m γ t : ℝ) (hm : 0 < m) (hγ : 0 < γ) (ht : 0 ≤ t) :
    2*m*t+7 ≤ (2*m/γ+7)*Real.exp (γ*t) := by
  calc
    _ ≤ (2*m/γ+7)*(γ*t+1) := by
      have he : 2*m/γ*(γ*t) = 2*m*t := by
        rw [← mul_assoc, div_mul_cancel₀ _ hγ.ne']
      linarith only [he, mul_nonneg hγ.le ht, (show 0 < 2*m/γ by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

theorem thermo_volume_bound (d b : ℕ) (c q γ t : ℝ)
    (hc : 0 < c) (hγ : 0 < γ) (ht : 0 ≤ t) (hslack : (d:ℝ)*γ ≤ c-q)
    (hb : (b:ℝ) ≤ 2*thermoSlope d c*t+7) :
    ((b^d:ℕ):ℝ) * Real.exp (-c*t) ≤
      (2*thermoSlope d c/γ+7)^d * Real.exp (-q*t) := by
  have hm := thermoSlope_pos d c hc
  have hu := hb.trans (affine_exp_bound _ _ _ hm hγ ht)
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hu d) (Real.exp_pos _).le).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hslack ht]

end
end IsingStability.Stopped
