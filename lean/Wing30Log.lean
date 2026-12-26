import Wing30Mixed

set_option autoImplicit false
namespace IsingStability.Stopped.Wing
noncomputable section

variable {x y a b ε t : ℝ}

theorem log_comparison (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) (h : |x-y| ≤ b) :
    |Real.log x - Real.log y| ≤ b / a := by
  have hx' := ha.trans_le hx
  have hy' := ha.trans_le hy
  have hp := (abs_nonneg _).trans h
  have hu {u v : ℝ} (hu : 0 < u) (hv : a ≤ v) (hd : u - v ≤ b) :
      Real.log u - Real.log v ≤ b/a := by
    have v0 := ha.trans_le hv
    rw [← Real.log_div hu.ne' v0.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hu v0)).trans
    exact (le_div_iff₀ ha).mpr (by
      rw [← div_self v0.ne',← sub_div,div_mul_eq_mul_div]
      exact (div_le_iff₀ v0).mpr ((mul_le_mul_of_nonneg_right hd ha.le).trans
        (mul_le_mul_of_nonneg_left hv hp)))
  exact abs_sub_le_iff.mpr ⟨hu hx' hy (abs_sub_le_iff.mp h).1,hu hy' hx (abs_sub_le_iff.mp h).2⟩

theorem density (hx : 0 < x) (hy : 0 < y)
    (hd : |Real.log x - Real.log y| ≤ t) (hε : Real.exp t - 1 ≤ ε) :
    |x-y| ≤ ε*y := by
  rw [← Real.log_div hx.ne' hy.ne'] at hd
  have h₁ := Real.exp_le_exp.mpr (abs_le.mp hd).2
  rw [Real.exp_log (div_pos hx hy)] at h₁
  have h₂ := Real.exp_le_exp.mpr (abs_le.mp hd).1
  rw [Real.exp_log (div_pos hx hy)] at h₂
  have h₃ := Real.add_one_le_exp (-t)
  have h₄ := Real.add_one_le_exp t
  have h₅ := mul_le_mul_of_nonneg_right (show 1 - ε ≤ Real.exp (-t) by linarith) hy.le
  exact abs_sub_le_iff.mpr ⟨by nlinarith [(div_le_iff₀ hy).mp h₁],
    by linarith [(le_div_iff₀ hy).mp h₂]⟩
end
end IsingStability.Stopped.Wing
