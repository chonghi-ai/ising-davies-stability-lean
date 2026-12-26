import Rate28All
import EntropyCalculus

/-! Lower the coefficient in the uniform zero-field gap estimate.
Use the existing entropy logarithm inequality and retain the remainder of
the strict six-layer radius. No additional spectral input is needed. -/

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

open Free Free.SL
variable {d L m : ℕ} {J β K W κ t δ x : ℝ}

theorem log_extra29 (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    20/21*x ≤ Real.log (1+x+x^2/2) := by
  have h := entropy_log_ratio (1+x+x^2/2) (by nlinarith)
  have hh : 0 ≤ x*(1-2*x)*(2+5*x) :=
    mul_nonneg (mul_nonneg hx (by linarith)) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+x+x^2/2+1)
  linarith only [h,hh]

theorem sharp_log29 (hd : 2 ≤ d) (hl : 256 ≤ L) (hm : 21*L ≤ 266*m)
    (hx : 0 ≤ x) (hu : x ≤ 1/2) (h : (1+x+x^2/2)^m ≤ 2*d*(L:ℝ)^d) :
    x * L ≤ 15*d*Real.log L := by
  rw [add_assoc] at h
  have ht := log_volume (by omega : 1 ≤ d) hl (by positivity) h
  rw [← add_assoc] at ht
  have hm' : 21*(L:ℝ) ≤ 266*m := by exact_mod_cast hm
  have hs := mul_le_mul_of_nonneg_left (log_extra29 hx hu) (Nat.cast_nonneg m)
  linarith only [ht, hs,mul_le_mul_of_nonneg_left hm' hx,mul_nonneg hx (Nat.cast_nonneg m)]

theorem small_scale29 (hd : 2 ≤ d) (hl : 3 ≤ L) (hs : L ≤ 255) :
    (L:ℝ) ≤ 15*(d:ℝ)^2 * Real.log L := by
  have h₂ : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hc : (2:ℝ)/3 ≤ Real.log 2 := by linarith [entropy_log_ratio 2 (by norm_num)]
  have ha := hc.trans (Real.log_le_log (by norm_num) h₂)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hf : 60 ≤ 15*(d:ℝ)^2 := by nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ Real.log L))
  by_cases h : 128 ≤ L
  · have hb : (2:ℝ)^7 ≤ L := by norm_num; exact_mod_cast h
    have he := Real.log_le_log (by positivity) hb
    rw [Real.log_pow,Nat.cast_ofNat] at he
    linarith [show (L:ℝ) ≤ 255 by exact_mod_cast hs]
  by_cases ht : 16 ≤ L
  · have hb : (2:ℝ)^4 ≤ L := by norm_num; exact_mod_cast ht
    have he := Real.log_le_log (by positivity) hb
    rw [Real.log_pow,Nat.cast_ofNat] at he
    linarith [show (L:ℝ) < 128 by exact_mod_cast Nat.lt_of_not_ge h]
  linarith [show (L:ℝ) < 16 by exact_mod_cast Nat.lt_of_not_ge ht]

theorem all_sides29 (hd : 2 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W) (hw : W ≤ d) :
    mswSpectralGap d L (β*J) ≤ 225*(d:ℝ)^4*(Real.log L / L)^2 := by
  have hp := (msw_gap_eigen d hl J β).1
  have h1 := (gap_bound hl J β d).trans (inv_le_one_of_one_le₀ (chi_one hl hJ hb d))
  have hs := Real.sqrt_le_one.mpr h1
  have hd0 : (0:ℝ) < d := by positivity
  have hl0 : (0:ℝ) < L := by positivity
  let g := mswSpectralGap d L (β*J)
  have ha : Real.sqrt g * L ≤ 15*(d:ℝ)^2*Real.log L := by
    by_cases hz : 256 ≤ L
    · let r := (L-1)/2-1
      have hr : 2*(r+1)+1 ≤ L := by unfold r; omega
      have hm : 6*(r/6) < r+1 := by omega
      have hu : 21*L ≤ 266*(r/6) := by unfold r; omega
      obtain ⟨_,_,he,hc⟩ := distant hK hk h hw hl hr
      have hx : Real.sqrt g / d ≤ 1/2 := by
        rw [div_le_iff₀ hd0]
        exact hs.trans (by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd])
      have hf := sharp_log29 hd hz hu (by positivity) hx
        (extra_power (by omega) hl (hm.trans_le he) hc)
      field_simp at hf
      linarith
    exact (mul_le_of_le_one_left hl0.le hs).trans (small_scale29 hd hl (by omega))
  have he : Real.sqrt g ≤ 15*(d:ℝ)^2*(Real.log L/L) := by
    field_simp
    linarith
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt hp.le] at ht
  exact ht.trans_eq (by ring)

theorem full_gap29 (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    mswSpectralGap d L (β*J) ≤ 225*(d:ℝ)^4*(Real.log L / L)^2 := by
  have hf := (he.trans_lt ENNReal.ofReal_lt_top).ne
  exact all_sides29 ((Pei.finite_iff hd hJ).mp hf).1 hl hJ hb (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ)
    (strong_actual hJ hb he) (Wcrit_bounds hJ hf).2.le


theorem full_time29 (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    slowScale (Real.log 2 / (225*(d:ℝ)^4)) L ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  slow_of_spectral_bound d (by omega) J β κ hJ hb hk (by positivity) (full_gap29 hd hl hJ hb he)

theorem full_distance29 (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (ht : 0 ≤ t) :
    Real.exp (-(225*(d:ℝ)^4*(Real.log L / L)^2)*t) ≤ gibbsDistance d L J 0 β κ t :=
  le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (full_gap29 hd hl hJ hb he)) ht)) (msw_distance d (by omega) J β κ t hk ht)

theorem full_error29 (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hδ : 0 < δ) :
    slowScale (Real.log (1/δ) / (225*(d:ℝ)^4)) L ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ := by
  have h3 : 3 ≤ L := by omega
  have ht := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J 0 β κ hk) _
    (gibbs_stationary h3 J 0 β κ hk) δ (gibbs_time_exists (d:=d) h3 J 0 β κ hJ hb hk δ hδ)
    _ le_rfl
  have hh := (full_distance29 hd hl hJ hb hk he ht.1).trans ht.2
  have hp := Real.log_pos (by exact_mod_cast (show 1 < L by omega) : (1:ℝ) < L)
  apply le_trans _ (eigen_time_scalar (by positivity) hδ hh)
  exact le_of_eq (by unfold slowScale; field_simp)

end
end IsingStability.Stopped.Susc.Rate
