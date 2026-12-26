import SlabClock
import ThinTimeScale

/-! # An extended observation window for a comparison with fixed-length paths -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology

def slabDelay (d n : ℕ) := ((n:ℝ)+1) / (4*Real.exp 1*d)

theorem thin_exp_three : Real.exp 1 ≤ 3 := by
  have h : Real.exp (1/6) ≤ 6/5 := by
    have he := Real.add_one_le_exp (-(1/6))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at he
    norm_num at he
    exact he
  calc
    Real.exp 1 = Real.exp (↑(6:ℕ)*(1/6)) := by norm_num
    _ = Real.exp (1/6) ^ 6 := Real.exp_natCast_mul _ _
    _ ≤ (6/5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h _
    _ ≤ 3 := by norm_num

theorem slabDelay_longer (d n : ℕ) (hd : 0 < d) :
    thinTime d n < slabDelay d n := by
  unfold thinTime slabDelay
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right thin_exp_three (Nat.cast_nonneg (α := ℝ) d)]

theorem thin_factorial (k : ℕ) :
    ((k:ℝ)/(2*Real.exp 1))^k / (k.factorial:ℝ) ≤ (1/2:ℝ)^k := by
  have h := Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k
  rw [show Real.exp (k:ℝ) = Real.exp 1 ^ k by rw [← Real.exp_natCast_mul,mul_one]] at h
  rw [div_pow, mul_pow, div_right_comm,one_div,inv_pow]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^k * Real.exp 1 ^ k)).trans ?_
  rw [div_mul_eq_div_div_swap, div_self (by positivity),one_div]

theorem slabError_small (d n : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ slabDelay d n) :
    2*slabError d n t ≤ (1/2:ℝ)^n / (↑(2*d) : ℝ) := by
  have hle : (↑(2*d) : ℝ)*t ≤ ((n+1:ℕ):ℝ)/(2*Real.exp 1) := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (↑(2*d) : ℝ))).trans ?_
    unfold slabDelay
    push_cast
    apply le_of_eq
    field_simp
    ring
  rw [slabError,speedTerm,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle (n+1))
    (by positivity : 0 ≤ ((n+1).factorial:ℝ))).trans (thin_factorial (n+1))
  rw [pow_succ (1/2:ℝ)] at he
  linarith

theorem slabError_paper (d n : ℕ) (hd : 0 < d) :
    2*slabError d n (thinTime d n) ≤ (1/2:ℝ)^n :=
  (slabError_small d n hd _ (thinTime_pos d n).le (slabDelay_longer d n hd).le).trans
    (div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2*d by omega)))

end
end IsingStability.Stopped

