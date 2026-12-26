import Cut27Rates

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL
noncomputable section
variable {d L : ℕ} {J β κ t : ℝ}

theorem susceptibility (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hl : 3 ≤ L) :
    timeFactor L (Wcrit d J) ≤ chi d L J β :=
  charged_chi (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ) (strong_actual hJ hb he) hl (by omega)

theorem timed (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hl : 3 ≤ L) (ht : 0 ≤ t) :
    Real.exp (-t / timeFactor L (Wcrit d J)) ≤ gibbsDistance d L J 0 β κ t :=
  charged_distance hk (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ) (strong_actual hJ hb he) hl ht

theorem factor_linear (hd : 0 < d) (hJ : 0 ≤ J) (he : criticalBeta d J ≠ ⊤)
    (hl : 3 ≤ L) : L / (2*(d:ℝ)) < timeFactor L (Wcrit d J) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hu : (L:ℝ) ≤ 2*((((L-1)/2 : ℕ)) : ℝ) + 2 := by
    exact_mod_cast (show L ≤ 2*((L-1)/2)+2 by omega)
  have hv : (0:ℝ) < (((L-1)/2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (L-1)/2 by omega)
  have ht := Wcrit_bounds hJ he
  apply lt_of_le_of_lt _ (add_lt_add_right (div_lt_div_of_pos_left hv ht.1 ht.2) 1)
  have hp : 0 < (d:ℝ) := by positivity
  field_simp
  linarith

/-- No critical-point estimate or temperature-dependent prefactor is needed. -/
theorem slow_linear (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hl : 3 ≤ L) :
    mswSpectralGap d L (β*J) < (2*(d:ℝ))/L ∧
    Real.log 2 * ((L:ℝ)/(2*d)) < gibbsHalfTime d J 0 β κ L := by
  have hf := factor_linear hd hJ (he.trans_lt ENNReal.ofReal_lt_top).ne hl
  have hp : 0 < (L:ℝ) / (2*(d:ℝ)) := by positivity
  obtain ⟨h₁,h₂⟩ := slow hJ hb hk he hl
  refine ⟨(spectral hJ hb he hl).trans_lt ?_,
    (mul_lt_mul_of_pos_left hf (Real.log_pos (by norm_num))).trans_le (h₁.trans h₂)⟩
  simpa only [inv_div] using inv_lt_inv₀ (hp.trans hf) hp |>.mpr hf

end
end IsingStability.Stopped.Susc.Free.SL
