import Rate28Gap
import OddObstruction

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

open Free.SL
variable {d L : ℕ} {J β κ t δ : ℝ}

theorem proposition64 (hd : 1 ≤ d) (hl : 32 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    slowScale (Real.log 2 / (9216*(d:ℝ)^4)) L ≤ classicalQuarterTime d J 0 β L ∧
    classicalQuarterTime d J 0 β L ≤ gibbsHalfTime d J 0 β κ L :=
  slow_of_spectral_bound d (by omega) J β κ hJ hb hk (by positivity) (quadratic hd hl hJ hb he)

theorem quadratic_distance (hd : 1 ≤ d) (hl : 32 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (ht : 0 ≤ t) :
    Real.exp (-(9216*(d:ℝ)^4*(Real.log L / L)^2)*t) ≤ gibbsDistance d L J 0 β κ t :=
  le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (quadratic hd hl hJ hb he)) ht)) (msw_distance d (by omega) J β κ t hk ht)

theorem quadratic_error (hd : 1 ≤ d) (hl : 32 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) (hδ : 0 < δ) :
    slowScale (Real.log (1/δ) / (9216*(d:ℝ)^4)) L ≤
      mixingTime (referenceGen d L J 0 β κ) (torusGibbs d L J 0 β) δ := by
  have h3 : 3 ≤ L := by omega
  have ht := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J 0 β κ hk) _
    (gibbs_stationary h3 J 0 β κ hk) δ (gibbs_time_exists (d:=d) h3 J 0 β κ hJ hb hk δ hδ)
    _ le_rfl
  have hh := (quadratic_distance hd hl hJ hb hk he ht.1).trans ht.2
  have hp := Real.log_pos (by exact_mod_cast (show 1 < L by omega) : (1:ℝ) < L)
  apply le_trans _ (eigen_time_scalar (by positivity) hδ hh)
  exact le_of_eq (by unfold slowScale; field_simp)

theorem no_poly (hd : 1 ≤ d) (hJ : 0 ≤ J) (hb : 0 ≤ β) (hk : 0 ≤ κ)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    ¬ HasPolyTime d (gibbsHalfTime d J 0 β κ) ∧
    ¬ HasPolyTime d (classicalQuarterTime d J 0 β) :=
  msw_no_poly (internal_msw hd hJ (he.trans_lt ENNReal.ofReal_lt_top).ne)
    J β κ hJ hb hk (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ)

end
end IsingStability.Stopped.Susc.Rate
