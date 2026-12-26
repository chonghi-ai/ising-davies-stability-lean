import Cov30Tilt

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

variable {R A B C : ℝ}
theorem optimize (ha : 0 < A) (hr : 0 ≤ R) (hu : R < 1)
    (ht : ∀ q : ℝ, 0 < q → q * |C-A*B| ≤ (B+q*C)*(1+q*A)*R) :
    (1-R)^2 * C ≤ (1+R)^2 * (A*B) ∧ (1-R)^2 * (A*B) ≤ (1+R)^2 * C := by
  have hl : 0 < 1-R := by linarith
  have hp : 0 < 1+R := by linarith
  have h₁ (q : ℝ) (hq : 0 < q) : q * (C-A*B) ≤ (B+q*C)*(1+q*A)*R :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hq.le).trans (ht q hq)
  have h₂ (q : ℝ) (hq : 0 < q) : q * (-(C-A*B)) ≤ (B+q*C)*(1+q*A)*R :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) hq.le).trans (ht q hq)
  have hp1 := h₁ ((1-R)/(A*(1+R))) (by positivity)
  have hp2 := h₂ ((1+R)/(A*(1-R))) (by positivity)
  field_simp at hp1 hp2
  constructor <;> linarith only [hp1,hp2]

theorem log_control (ha : 0 < A) (hb : 0 < B) (hr : 0 ≤ R) (hu : R ≤ 1/2)
    (ht : (1-R)^2 * A ≤ (1+R)^2 * B) : Real.log A - Real.log B ≤ 8 * R := by
  have hl : 0 < 1-R := by linarith
  have hp : 0 < 1+R := by linarith
  have ht' := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) ha.ne',Real.log_mul (by positivity) hb.ne',
    Real.log_pow,Real.log_pow] at ht'
  have hz := Real.log_le_sub_one_of_pos (div_pos hp hl)
  rw [Real.log_div hp.ne' hl.ne'] at hz
  have hx : (1+R)/(1-R) ≤ 4*R+1 := by
    rw [div_le_iff₀ hl]
    nlinarith only [mul_nonneg hr (sub_nonneg.mpr hu)]
  norm_num at ht'
  linarith

theorem optimize_log (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hr : 0 ≤ R) (hu : R ≤ 1/2)
    (ht : ∀ q : ℝ, 0 < q → q * |C-A*B| ≤ (B+q*C)*(1+q*A)*R) :
    |Real.log C - Real.log (A*B)| ≤ 8 * R := by
  obtain ⟨h₁,h₂⟩ := optimize ha hr (by linarith) ht
  exact abs_sub_le_iff.mpr ⟨log_control hc (mul_pos ha hb) hr hu h₁,
    log_control (mul_pos ha hb) hc hr hu h₂⟩

end
end IsingStability.Stopped.DSS
