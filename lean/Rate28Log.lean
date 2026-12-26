import Rate28Scalar

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

variable {d L m : ℕ} {x g : ℝ}

theorem log_scale (hl : 32 ≤ L) (hd : 1 ≤ d) (hm : L ≤ 24*m)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (h : (1+x)^m ≤ 2*d*(L:ℝ)^d) :
    x * L ≤ 96*d*Real.log L := by
  have hp : (0:ℝ) < 1+x := by positivity
  have hl' : (2:ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
  have hl0 : (0:ℝ) < L := by linarith
  have hs : x/2 ≤ Real.log (1+x) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
    field_simp
    nlinarith
  have hd' : 2*(d:ℝ) ≤ (L:ℝ)^d :=
    (show 2*(d:ℝ) ≤ 2^d by exact_mod_cast two_dim d hd).trans (pow_le_pow_left₀ (by norm_num) hl' _)
  have ht : (1+x)^m ≤ ((L:ℝ)^d)^2 := h.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hd' (by positivity))
  have hlog := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have hm' : (L:ℝ) ≤ 24*m := by exact_mod_cast hm
  linarith only [hlog,mul_le_mul_of_nonneg_left hm' hx,
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg m)]

theorem scale_gap (hl : 32 ≤ L) (hd : 1 ≤ d) (hm : L ≤ 24*m)
    (hp : 0 < g) (hu : g ≤ 1) (h : (1+Real.sqrt g/d)^m ≤ 2*d*(L:ℝ)^d) :
    g ≤ 9216*(d:ℝ)^4*(Real.log L / L)^2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by positivity
  have hl0 : (0:ℝ) < L := by positivity
  have hx : Real.sqrt g / d ≤ 1 := by
    rw [div_le_iff₀ hd0, one_mul]
    exact (Real.sqrt_le_one.mpr hu).trans hd'
  have ha := log_scale hl hd hm (by positivity) hx h
  have hb : Real.sqrt g ≤ 96 * (d:ℝ)^2 * (Real.log L / L) := by
    field_simp at ha ⊢
    linarith
  have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt hp.le] at hc
  exact hc.trans_eq (by ring)

theorem amplification (hd : 1 ≤ d) (hl : 3 ≤ L) (J β : ℝ) :
    2/rho d L J β - 1 = 1 + (Real.sqrt (mswSpectralGap d L (β*J))/d)^2/2 := by
  have hp := (msw_gap_eigen d hl J β).1
  rw [rho, div_inv_eq_mul,div_pow, Real.sq_sqrt hp.le]
  have hd0 : (0:ℝ) < d := by positivity
  field_simp
  ring

end
end IsingStability.Stopped.Susc.Rate
