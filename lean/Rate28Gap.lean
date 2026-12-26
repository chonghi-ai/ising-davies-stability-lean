import Rate28Filter
import Rate28Shell

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Rate
noncomputable section

open Free Free.SL
variable {d L : ℕ} {J β K W : ℝ}

theorem charged_quadratic (hd : 1 ≤ d) (hl : 32 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (hK : 0 ≤ K) (hk : K ≤ β*J) (h : Charged d K W) (hw : W ≤ d) :
    mswSpectralGap d L (β*J) ≤ 9216*(d:ℝ)^4*(Real.log L / L)^2 := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨hr,hm,hu⟩ := rounded hl
  obtain ⟨_,_,he,hc⟩ := distant hK hk h hw h3 hr
  have h1 := (gap_bound h3 J β d).trans (inv_le_one_of_one_le₀ (chi_one h3 hJ hb d))
  exact scale_gap hl hd hu (msw_gap_eigen d h3 J β).1 h1
    (power_test h3 J β hd (hm.trans_le he) hc)

theorem quadratic (hd : 1 ≤ d) (hl : 32 ≤ L) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (he : criticalBeta d J ≤ ENNReal.ofReal β) :
    mswSpectralGap d L (β*J) ≤ 9216*(d:ℝ)^4*(Real.log L / L)^2 :=
  charged_quadratic hd hl hJ hb (mul_nonneg ENNReal.toReal_nonneg hJ)
    (mul_le_mul_of_nonneg_right (excluded_glb hb he).2 hJ)
    (strong_actual hJ hb he) (Wcrit_bounds hJ (he.trans_lt ENNReal.ofReal_lt_top).ne).2.le

theorem critical_spectral (hd : 1 ≤ d) (hJ : 0 ≤ J) (hf : criticalBeta d J ≠ ⊤)
    (hk : (criticalBeta d J).toReal*J ≤ K) (hl : 32 ≤ L) :
    mswSpectralGap d L K ≤ 9216*(d:ℝ)^4*(Real.log L / L)^2 := by
  have hp : 0 ≤ (criticalBeta d J).toReal*J := mul_nonneg ENNReal.toReal_nonneg hJ
  simpa only [mul_one] using charged_quadratic hd hl zero_le_one (hp.trans hk)
    hp (by simpa using hk : (criticalBeta d J).toReal*J ≤ K*1)
    (strong_charged hJ (criticalBeta_glb hf)) (Wcrit_bounds hJ hf).2.le

theorem internal_msw (hd : 1 ≤ d) (hJ : 0 ≤ J) (hf : criticalBeta d J ≠ ⊤) :
    MSWInput d ((criticalBeta d J).toReal*J) :=
  ⟨9216*(d:ℝ)^4, by positivity, 32, fun _ hk _ _ hl _ => critical_spectral hd hJ hf hk hl⟩

end
end IsingStability.Stopped.Susc.Rate
