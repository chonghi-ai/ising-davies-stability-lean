import RegionalComparison
import RegionSharp

/-! # Thresholds for regions without active sites -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

open Filter Topology
variable {d L : ℕ} (J h β κ : ℝ) (A : Finset (TorusSite d L))
variable (hl : 3 ≤ L) (hJ : 0 < J) (hb : 0 ≤ β) (hk : 0 ≤ κ)

include hl in
theorem inactive_quarter (ha : activeSites A = ∅) : frozenQuarter J h β A = 0 := by
  have he := frozenQuarter_le J h β A hl
  exact le_antisymm ((he 0).mpr ⟨le_rfl,by rw [empty_frozenWorst J h β A ha 0 le_rfl]; norm_num⟩)
    (((he _).mp le_rfl).1)

include hl hJ hb in
theorem inactive_zero_bath_times (ha : activeSites A = ∅) :
    regionHalf J h β 0 A = 0 ∧ strictHalfTime (regionD J h β 0 A) = 0 := by
  have ht := regional_time_comparison J h β 0 A hl hJ hb le_rfl
  rw [inactive_quarter J h β A hl ha] at ht
  have he : regionHalf J h β 0 A = 0 :=
    le_antisymm (by simpa [logDelay,maskCost,ha] using ht.2) ht.1
  have hu := strict_region_sandwich J h β 0 A hl hJ hb le_rfl
  rw [he,mul_zero] at hu
  exact ⟨he,le_antisymm hu.2 hu.1⟩

include hl hJ hb in
theorem singleton_times (hd : 0 < d) (ha : A.card = 1) (hp : 0 < κ) :
    regionHalf J h β κ A = Real.log 2 / (2*κ) ∧
    strictHalfTime (regionD J h β κ A) = Real.log 2 / (2*κ) ∧
    regionD J h β κ A (Real.log 2 / (2*κ)) = 1/2 := by
  let T := Real.log 2 / (2*κ)
  have hT : 0 < T := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hd' (t : ℝ) (ht : 0 ≤ t) : regionD J h β κ A t = Real.exp (-(2*κ)*t) := by
    simpa [regionD,restrictionLimit,hp.ne'] using singleton_distance J h β κ A hd hl ha hp t ht
  have he : regionD J h β κ A T = 1/2 := by
    rw [hd' _ hT.le, neg_mul, Real.exp_neg, mul_div_cancel₀ _ (by positivity : (2:ℝ)*κ ≠ 0),
      Real.exp_log (by norm_num),one_div]
  have hs (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
      regionD J h β κ A t < regionD J h β κ A s := by
    rw [hd' _ hs,hd' _ (hs.trans hst.le),Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_left hst (by simp [hp])
  have hh := regionHalf_le J h β κ A hl hJ hb hp.le
  have htime : regionHalf J h β κ A = T := by
    refine le_antisymm ((hh _).mpr ⟨hT.le,he.le⟩) (le_of_not_gt fun hlt => ?_)
    obtain ⟨hz,hval⟩ := (hh _).mp le_rfl
    exact (hs _ T hz hlt).not_ge (hval.trans he.ge)
  refine ⟨htime, le_antisymm ?_
    (htime.ge.trans (strict_region_sandwich J h β κ A hl hJ hb hp.le).1),he⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  exact csInf_le ⟨0,fun _ hx => hx.1.le⟩ ⟨add_pos hT hε,
    (hs T (T + ε) hT.le (lt_add_of_pos_right _ hε)).trans_eq he⟩

end
end IsingStability.Stopped

