import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The comparison torus and a polylogarithmic time budget

For comparison side b = 2 s n + 3, eventually b ≤ n². Thus the
logarithm of the comparison volume is at most a fixed multiple of
log n, and the extra log n needed for the floor estimate costs
one power of the logarithm. The exponent q may be any positive real.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def polyTime (d b : ℕ) (a q : ℝ) : ℝ :=
  a * Real.log (Real.exp 1 * ((b^d : ℕ) : ℝ)) ^ q

theorem comparison_log_pos (d b : ℕ) (hb : 3 ≤ b) :
    0 < Real.log (Real.exp 1 * ((b^d : ℕ) : ℝ)) := by
  have h : (1:ℝ) ≤ ((b^d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow d b (by omega)
  exact Real.log_pos ((Real.one_lt_exp_iff.mpr (zero_lt_one : (0:ℝ) < 1)).trans_le
    (le_mul_of_one_le_right (Real.exp_pos _).le h))

theorem polyTime_pos (d b : ℕ) (a q : ℝ) (hb : 3 ≤ b) (ha : 0 < a) :
    0 < polyTime d b a q :=
  mul_pos ha (Real.rpow_pos_of_pos (comparison_log_pos d b hb) q)

theorem comparison_log_le (d s n : ℕ) (hn : 2*s+3 ≤ n) (hl : 1 ≤ Real.log (n:ℝ)) :
    Real.log (Real.exp 1 * (((2*s*n+3)^d : ℕ) : ℝ)) ≤
      (1+2*(d:ℝ)) * Real.log (n:ℝ) := by
  have hb : 2*s*n+3 ≤ n^2 := by
    calc
      _ ≤ (2*s+3)*n := by rw [add_mul]; omega
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < ((2*s*n+3 : ℕ) : ℝ))
    (show ((2*s*n+3 : ℕ) : ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hb)
  rw [Real.log_pow] at hlog
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Nat.cast_pow, Real.log_pow]
  refine (add_le_add hl (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d))).trans_eq ?_
  ring

theorem polyTime_slow (d s : ℕ) (a q : ℝ) (ha : 0 < a) (hq : 0 < q) :
    Tendsto (fun n : ℕ => polyTime d (2*s*n+3) a q * Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0) := by
  have ho : Tendsto (fun n : ℕ => Real.log (n:ℝ) ^ (q+1) / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (q+1) zero_lt_one).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hmajor := ho.const_mul (a * (1+2*(d:ℝ)) ^ q)
  rw [mul_zero] at hmajor
  refine squeeze_zero' ?_ ?_ hmajor
  · exact Eventually.of_forall fun n => div_nonneg
      (mul_nonneg (polyTime_pos _ _ _ _ (by omega) ha).le (Real.log_natCast_nonneg n))
      (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop (2*s+3),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n hn hl
  have hl' : 0 < Real.log (n:ℝ) := zero_lt_one.trans_le hl
  have h := Real.rpow_le_rpow (comparison_log_pos _ _ (by omega)).le
    (comparison_log_le d s n hn hl) hq.le
  rw [Real.mul_rpow (by positivity) hl'.le] at h
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h ha.le) hl'.le) (Nat.cast_nonneg n)).trans_eq ?_
  rw [Real.rpow_add_one hl'.ne']
  ring

end
end IsingStability.Stopped
