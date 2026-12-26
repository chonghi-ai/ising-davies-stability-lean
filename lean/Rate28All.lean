import Rate28Sharp
import Peierls28Ends

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

open Free Free.SL
variable {d L : ℕ} {J β K W κ t δ : ℝ}

theorem all_sides (hd : 2 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W) (hw : W ≤ d) :
    mswSpectralGap d L (β*J) ≤ 256*(d:ℝ)^4*(Real.log L / L)^2 := by
  have hp := (msw_gap_eigen d hl J β).1
  have h1 := (gap_bound hl J β d).trans (inv_le_one_of_one_le₀ (chi_one hl hJ hb d))
  have hs := Real.sqrt_le_one.mpr h1
  have hd0 : (0:ℝ) < d := by positivity
  have hl0 : (0:ℝ) < L := by positivity
  let g := mswSpectralGap d L (β*J)
  have ha : Real.sqrt g * L ≤ 16*(d:ℝ)^2*Real.log L := by
    by_cases hz : 256 ≤ L
    · let r := (L-1)/2-1
      have hr : 2*(r+1)+1 ≤ L := by unfold r; omega
      have hm : 6*(r/6) < r+1 := by omega
      have hu : L ≤ 13*(r/6) := by unfold r; omega
      obtain ⟨_,_,he,hc⟩ := distant hK hk h hw hl hr
      have hx : Real.sqrt g / d ≤ 1/2 := by
        rw [div_le_iff₀ hd0]
        exact hs.trans (by linarith [show (2:ℝ) ≤ d by exact_mod_cast hd])
      have hf := sharp_log hd hz hu (by positivity) hx
        (extra_power (by omega) hl (hm.trans_le he) hc)
      field_simp at hf
      linarith
    exact (mul_le_of_le_one_left hl0.le hs).trans (small_scale hd hl (by omega))
  have he : Real.sqrt g ≤ 16*(d:ℝ)^2*(Real.log L/L) := by
    field_simp
    linarith
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt hp.le] at ht
  exact ht.trans_eq (by ring)

theorem full_gap (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    mswSpectralGap d L (β*J) ≤ 256*(d:ℝ)^4*(Real.log L / L)^2 := by
  have hf := (he.trans_lt ENNReal.ofReal_lt_top).ne
  exact all_sides ((Pei.finite_iff hd hJ).mp hf).1 hl hJ hb (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ)
    (strong_actual hJ hb he) (Wcrit_bounds hJ hf).2.le


theorem full_time (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    slowScale (Real.log 2 / (256*(d:ℝ)^4)) L ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  slow_of_spectral_bound d (by omega) J β κ hJ hb hk (by positivity) (full_gap hd hl hJ hb he)

theorem full_distance (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (ht : 0 ≤ t) :
    Real.exp (-(256*(d:ℝ)^4*(Real.log L / L)^2)*t) ≤ gibbsDistance d L J 0 β κ t :=
  le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (full_gap hd hl hJ hb he)) ht)) (msw_distance d (by omega) J β κ t hk ht)

theorem full_error (hd : 1 ≤ d) (hl : 3 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hδ : 0 < δ) :
    slowScale (Real.log (1/δ) / (256*(d:ℝ)^4)) L ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ := by
  have h3 : 3 ≤ L := by omega
  have ht := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J 0 β κ hk) _
    (gibbs_stationary h3 J 0 β κ hk) δ (gibbs_time_exists (d:=d) h3 J 0 β κ hJ hb hk δ hδ)
    _ le_rfl
  have hh := (full_distance hd hl hJ hb hk he ht.1).trans ht.2
  have hp := Real.log_pos (by exact_mod_cast (show 1 < L by omega) : (1:ℝ) < L)
  apply le_trans _ (eigen_time_scalar (by positivity) hδ hh)
  exact le_of_eq (by unfold slowScale; field_simp)

end
end IsingStability.Stopped.Susc.Rate
