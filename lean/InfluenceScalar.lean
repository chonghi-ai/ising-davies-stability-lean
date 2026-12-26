import IsingRates
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Single-clock sensitivity

The signed increment is nonnegative for nonnegative coupling and decreases
with the absolute midpoint of the two fields. The hyperbolic identity below
makes the parity improvement at zero field explicit.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem influence_tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

theorem influence_cosh_le {x y : ℝ} (h : |x| ≤ |y|) : Real.cosh x ≤ Real.cosh y := by
  rw [← Real.cosh_abs x, ← Real.cosh_abs y, Real.cosh_eq, Real.cosh_eq,
    Real.exp_neg, Real.exp_neg]
  have hx := Real.exp_pos |x|
  have hy := Real.exp_pos |y|
  have h₁ := Real.exp_le_exp.mpr h
  have h₂ : 1 ≤ Real.exp |x| * Real.exp |y| := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    positivity
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

def fieldJump (c y : ℝ) : ℝ := (Real.tanh (y+c) - Real.tanh (y-c)) / 2

theorem fieldJump_eq (c y : ℝ) :
    fieldJump c y = Real.sinh (2*c) / (Real.cosh (2*y) + Real.cosh (2*c)) := by
  have ha : Real.sinh (2*c) =
      Real.sinh (y+c) * Real.cosh (y-c) - Real.cosh (y+c) * Real.sinh (y-c) := by
    rw [← Real.sinh_sub, show y+c-(y-c) = 2*c by ring]
  have hb : Real.cosh (2*y) + Real.cosh (2*c) =
      2 * Real.cosh (y+c) * Real.cosh (y-c) := by
    rw [show 2*y = y+c+(y-c) by ring, show 2*c = y+c-(y-c) by ring,
      Real.cosh_add, Real.cosh_sub (y+c) (y-c)]
    ring
  rw [fieldJump, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, ha, hb]
  have hp := Real.cosh_pos (y+c)
  have hq := Real.cosh_pos (y-c)
  field_simp

theorem fieldJump_antitone {c x y : ℝ} (hc : 0 ≤ c) (h : |x| ≤ |y|) :
    fieldJump c y ≤ fieldJump c x := by
  rw [fieldJump_eq, fieldJump_eq]
  refine div_le_div_of_nonneg_left ?_ (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
    (add_le_add_left (influence_cosh_le ?_) _)
  · rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem fieldJump_center (c : ℝ) : fieldJump c 0 = Real.tanh c := by
  rw [fieldJump, zero_add, zero_sub, Real.tanh_neg]
  ring

theorem fieldJump_next (c : ℝ) : fieldJump c c = Real.tanh (2*c) / 2 := by
  rw [fieldJump, sub_self, Real.tanh_zero, sub_zero, two_mul]

theorem influence_plane_iff (x : ℝ) :
    2 * Real.tanh (2*x) < 1 ↔ x < Real.log 3 / 4 := by
  rw [Real.tanh_eq, ← mul_div_assoc, div_lt_iff₀ (by positivity : 0 <
    Real.exp (2*x) + Real.exp (-(2*x)))]
  calc
    _ ↔ Real.exp (2*x) < 3 * Real.exp (-(2*x)) := by constructor <;> intro h <;> linarith
    _ ↔ Real.exp (4*x) < 3 := by
      rw [← div_lt_iff₀ (Real.exp_pos _), ← Real.exp_sub, show 2*x - -(2*x) = 4*x by ring]
    _ ↔ _ := by
      rw [← Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
      constructor <;> intro h <;> linarith

end
end IsingStability.Stopped

