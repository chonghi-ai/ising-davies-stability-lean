import HeatEigenTest
import Theorem52
import ClassicalTimeOrder

/-! # Spectral lower bounds at arbitrary positive error thresholds. -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

theorem eigen_time_scalar {r t δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (he : Real.exp (-r*t) ≤ δ) : Real.log (1/δ) / r ≤ t := by
  rw [one_div,Real.log_inv,div_le_iff₀ hr]
  linarith only [(Real.le_log_iff_exp_le hδ).mpr he]

variable {d L : ℕ} (hl : 3 ≤ L) (J h β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (r : ℝ) (hr : 0 < r) (f : Spin (TorusSite d L) → ℝ) (hf : f ≠ 0)
    (he : heatQ (torusProb J h β) f = (-r) • f)
include hl hJ hβ hr hf he

theorem gibbs_time_ge_eigen (κ : ℝ) (hk : 0 ≤ κ) (δ : ℝ) (hδ : 0 < δ) :
    Real.log (1/δ) / r ≤ mixingTime (referenceGen d L J h β κ) (torusGibbs d L J h β) δ := by
  have ht := mixingDistance_le_of_mixingTime _ (zero_gen_gkls J h β κ hk) _
    (gibbs_stationary hl J h β κ hk) δ (gibbs_time_exists (d:=d) hl J h β κ hJ hβ hk δ hδ)
    _ le_rfl
  exact eigen_time_scalar hr hδ
    ((gibbs_distance_ge_eigen hl J h β r hr f hf he κ _ hk ht.1).trans ht.2)

theorem classical_time_ge_eigen (δ : ℝ) (hδ : 0 < δ) :
    Real.log (1/(2*δ)) / r ≤ classicalTime d L J h β δ := by
  obtain ⟨x,hx⟩ := heat_eigen_witness hl J h β r hr f hf he
  obtain ⟨ht,hT⟩ := classical_time_attained (d:=d) J h β hl hJ hβ δ hδ
  exact eigen_time_scalar hr (by positivity)
    ((hx _ ht).1.trans (mul_le_mul_of_nonneg_left (hT x) (by norm_num)))

theorem eigen_quarter_half (κ : ℝ) (hk : 0 ≤ κ) :
    Real.log 2 / r ≤ classicalQuarterTime d J h β L ∧
    classicalQuarterTime d J h β L ≤ gibbsHalfTime d J h β κ L := by
  refine ⟨?_,classical_time_le_gibbs d L hl J h β κ hJ hβ hk⟩
  simpa only [classicalQuarterTime,show (1/(2*(1/4)):ℝ) = 2 by norm_num] using
    classical_time_ge_eigen hl J h β hJ hβ r hr f hf he (1/4) (by norm_num)

end
end IsingStability.Stopped

