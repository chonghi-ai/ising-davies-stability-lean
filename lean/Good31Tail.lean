import Good31Guards
import Plus31Cube

set_option autoImplicit false
namespace IsingStability.Stopped.Good
noncomputable section

open Filter Topology Susc.Free
variable {d N : ℕ} {h c : ℝ}

def speed (h : ℝ) : ℝ := min h (Real.log (Real.cosh h ^ 2))

theorem speed_pos (hh : 0 < h) : 0 < speed h := by
  apply lt_min hh
  apply Real.log_pos
  have h₁ : 1 < Real.cosh h := by
    rw [Real.cosh_eq,Real.exp_neg]
    have he := Real.one_lt_exp_iff.mpr hh
    have hp := Real.exp_pos h
    field_simp
    nlinarith [sq_pos_of_pos (sub_pos.mpr he)]
  nlinarith

theorem forward_cost (hh : 0 < h) (n : ℕ) :
    Light.rate h (2*n^2) ≤ Real.exp (-speed h * (n:ℝ)^2) := by
  let B := Real.cosh h ^ 2
  have hp : 0 < B := pow_pos (Real.cosh_pos _) _
  have hl : 0 < Real.log B := (speed_pos hh).trans_le (min_le_right _ _)
  change (B^(2*n^2+1))⁻¹ ≤ _
  rw [← Real.exp_log (pow_pos hp _),Real.log_pow,← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff]
  push_cast
  apply (mul_le_mul_of_nonneg_right (show speed h ≤ Real.log B from min_le_right _ _)
    (sq_nonneg (n:ℝ))).trans
  rw [mul_comm]
  gcongr
  nlinarith [sq_nonneg (n:ℝ)]

theorem absorb (d : ℕ) {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C * volume d (4*n^2) * Real.exp (-c*(n:ℝ)^2) ≤
      Real.exp (-(c/2)*(n:ℝ)^2) := by
  filter_upwards [eventual_volume d hC (half_pos hc)] with n hn
  refine (mul_le_mul_of_nonneg_right hn.le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hv : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  linarith [mul_le_mul_of_nonneg_left hv hc.le]

theorem plus_tail (d : ℕ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, volume d (2*n^2) * Light.rate h (2*n^2) ≤
      Real.exp (-(speed h/2)*(n:ℝ)^2) := by
  filter_upwards [absorb d zero_le_one (speed_pos hh)] with n hn
  rw [one_mul] at hn
  exact (mul_le_mul (vol_mono d (by omega : 2*n^2 ≤ 4*n^2))
    (forward_cost hh n) (Light.rate_pos h _).le (vol_pos d _).le).trans hn

theorem minus_size (d R : ℕ) :
    2 * ((R:ℝ)+1) * (Fintype.card (SL.Vertex d R)+(1:ℝ)) ≤ 6 * volume (d+1) R := by
  apply (mul_le_mul_of_nonneg_left (size_v d R) (by positivity : (0:ℝ) ≤ 2 * ((R:ℝ)+1))).trans
  have hv := vol_pos d R
  rw [show volume (d+1) R = volume d R * (2*(R:ℝ)+3) from pow_succ _ _]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hv.le]

theorem minus_tail (d : ℕ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, let R : ℕ := 4*n^2
      2 * (((R:ℝ)+1) * (Fintype.card (SL.Vertex d R)+(1:ℝ)) * Real.exp (-h*(n:ℝ)^2)) ≤
        Real.exp (-(speed h/2)*(n:ℝ)^2) := by
  filter_upwards [absorb (d+1) (by norm_num : (0:ℝ) ≤ 6) (speed_pos hh)] with n hn
  dsimp only
  rw [← mul_assoc,← mul_assoc]
  apply le_trans _ hn
  exact mul_le_mul (minus_size _ _)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (show speed h ≤ h from min_le_left _ _)) (sq_nonneg _)))
    (Real.exp_pos _).le (mul_nonneg (by norm_num) (vol_pos _ _).le)

end
end IsingStability.Stopped.Good
