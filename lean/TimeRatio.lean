import Theorem52

/-!
# Side-normalized mixing times

Polylogarithmic control forces the ratio τ(b) log b / b to vanish
along all side lengths. Monotonicity is used only for the explicit
upper bound, without comparing mixing times at distinct sizes.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

theorem poly_time_ratio {d : ℕ} (τ : ℕ → ℝ) (hp : ∀ b, 3 ≤ b → 0 < τ b)
    (hl : HasPolyTime d τ) :
    Tendsto (fun b : ℕ => τ b * Real.log (b:ℝ) / (b:ℝ)) atTop (𝓝 0) := by
  obtain ⟨a,q,ha,hq,ht⟩ := hl
  refine squeeze_zero' ?_ ?_ (polyTime_slow d 1 a q ha hq)
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
    exact div_nonneg (mul_nonneg (hp b hb).le (Real.log_natCast_nonneg b)) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with b hb
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((ht b hb).trans ?_) (Real.log_natCast_nonneg _))
    (Nat.cast_nonneg _)
  have h : ((b^d : ℕ) : ℝ) ≤ (((2*1*b+3)^d : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left (by omega) d)
  have hlog := Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (comparison_log_pos d b hb).le hlog hq.le) ha.le

theorem log_time_ratio {d : ℕ} (τ : ℕ → ℝ) (hp : ∀ b, 3 ≤ b → 0 < τ b)
    (hl : HasLogTime d τ) :
    Tendsto (fun b : ℕ => τ b * Real.log (b:ℝ) / (b:ℝ)) atTop (𝓝 0) := by
  obtain ⟨a,ha,h⟩ := hl
  exact poly_time_ratio (d := d) τ hp ⟨a,1,ha,zero_lt_one,h⟩

end
end IsingStability.Stopped
