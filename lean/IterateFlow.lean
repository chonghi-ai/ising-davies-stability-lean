import CutVolterra
import DualHermitian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Iterating a half contraction at arbitrary real times

Only the full blocks of duration T need the half estimate.
At the residual time we record the exact growth factor, which is
one at every multiple of T. The estimates at multiples of T do
not require any propagation hypothesis.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem step_remainder (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ t - (⌊t/T⌋₊ : ℝ) * T ∧ t - (⌊t/T⌋₊ : ℝ) * T < T := by
  have hlo := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have hhi := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
  exact ⟨sub_nonneg.mpr hlo, by linarith only [hhi]⟩

theorem half_pow_exp (n : ℕ) :
    (1/2:ℝ)^n = Real.exp ((n : ℝ) * -Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]

theorem half_pow_floor_lt (T : ℝ) (hT : 0 < T) (t : ℝ) :
    (1/2:ℝ)^⌊t/T⌋₊ < 2 * Real.exp (-(Real.log 2 / T)*t) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr := mul_lt_mul_of_pos_left ((div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T)))
    (div_pos hl hT)
  rw [mul_left_comm _ _ T, div_mul_cancel₀ _ hT.ne'] at hr
  conv_rhs => lhs; rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [half_pow_exp, ← Real.exp_add, Real.exp_lt_exp]
  linarith only [hr]

theorem half_pow_floor (T : ℝ) (hT : 0 < T) (t : ℝ) :
    (1/2:ℝ)^⌊t/T⌋₊ ≤ 2 * Real.exp (-(Real.log 2 / T)*t) :=
  (half_pow_floor_lt T hT t).le

theorem observable_flow_hermitian {U : Type} [Fintype U] [DecidableEq U] (D : EndBlock U)
    (hD : IsGKLS D) (t : ℝ) (O : Block U) (hO : O.IsHermitian) :
    (EntryFlow.flow (observableDual D) t O).IsHermitian := by
  rw [← flowDual_eq_exp D hD]
  exact flowDual_hermitian D hD t O hO

variable {d L : ℕ} (D : EndBlock (Spin (TorusSite d L))) (hD : IsGKLS D)
  (m T : ℝ) (hm : 0 ≤ m) (hT : 0 < T)
  (hp : ∀ t, 0 ≤ t → ∀ O, totalQ (EntryFlow.flow (observableDual D) t O) ≤
    Real.exp (m*t) * totalQ O)
  (half : ∀ O : Block (Spin (TorusSite d L)), O.IsHermitian →
    totalQ (EntryFlow.flow (observableDual D) T O) ≤ (1/2) * totalQ O)

include hD half in
theorem iterate_oscillation_steps (n : ℕ) (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian) :
    totalQ (EntryFlow.flow (observableDual D) (n*T) O) ≤ (1/2:ℝ)^n * totalQ O := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, entryFlow_at_zero, pow_zero, one_mul, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, EntryFlow.add, pow_succ', mul_assoc]
    exact (half _ (observable_flow_hermitian D hD _ O hO)).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

include hD hT hp half in
theorem iterate_oscillation_floor (t : ℝ) (ht : 0 ≤ t)
    (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian) :
    totalQ (EntryFlow.flow (observableDual D) t O) ≤
      Real.exp (m * (t - (⌊t/T⌋₊ : ℝ)*T)) * (1/2:ℝ)^⌊t/T⌋₊ * totalQ O := by
  let n := ⌊t/T⌋₊
  have hu := (step_remainder T hT t ht).1
  have hb := hp _ hu (EntryFlow.flow (observableDual D) (n*T) O)
  rw [← EntryFlow.add, sub_add_cancel] at hb
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (iterate_oscillation_steps D hD T half n O hO) (Real.exp_pos _).le)

include hD hm hT hp half in
theorem iterate_oscillation (t : ℝ) (ht : 0 ≤ t)
    (O : Block (Spin (TorusSite d L))) (hO : O.IsHermitian) :
    totalQ (EntryFlow.flow (observableDual D) t O) ≤
      2 * Real.exp (m*T) * Real.exp (-(Real.log 2 / T)*t) * totalQ O := by
  refine (iterate_oscillation_floor D hD m T hT hp half t ht O hO).trans
    (mul_le_mul_of_nonneg_right ?_ (totalQ_nonneg O))
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (step_remainder T hT t ht).2.le hm)) (half_pow_floor T hT t)
    (by positivity) (Real.exp_pos _).le

end
end IsingStability.Stopped
