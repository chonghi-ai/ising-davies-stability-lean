import EntropyForm
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Scalar calculus for entropy and the square-root dissipation estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology


theorem entropy_log_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.log x⁻¹ x := by
  have he : HasDerivAt Real.exp x (Real.log x) := by
    simpa only [smul_eq_mul,mul_one,Real.exp_eq_exp_ℝ.symm,Real.exp_log hx] using
      hasDerivAt_exp_smul_const (1:ℝ) (Real.log x)
  exact HasDerivAt.of_local_left_inverse (Real.continuousAt_log hx.ne') he hx.ne'
    ((lt_mem_nhds hx).mono fun y hy => Real.exp_log hy)

theorem entropy_mul_log_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ => r * Real.log r) (1 + Real.log x) x := by
  refine ((hasDerivAt_id' x).fun_mul (entropy_log_deriv hx)).congr_deriv ?_
  rw [one_mul,mul_inv_cancel₀ hx.ne',add_comm]

theorem entropy_mul_log_cont : Continuous (fun x : ℝ => x * Real.log x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply continuousAt_iff_punctured_nhds.mpr
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero)
    have hh : Tendsto (fun z : ℝ => |z| * Real.log z) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Function.comp_def,Real.log_inv, Real.log_abs, div_eq_mul_inv,mul_comm] using h.neg
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [zero_mul,sub_zero,Real.norm_eq_abs,abs_mul,abs_abs,abs_zero] using hh.abs
  exact continuousAt_id.mul (Real.continuousAt_log hx)

/-- A one-sided derivative comparison on a closed interval. At 0, only
continuity is needed. -/
theorem entropy_rising (T : ℝ) (hT : 0 ≤ T) (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hd : ∀ t : ℝ, 0 < t → t ≤ T → ∃ z : ℝ, 0 ≤ z ∧ HasDerivAt f z t) :
    0 ≤ f T := by
  by_contra! hbad
  let u := fun t => f t / (t+1)
  have hp (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 < t+1 := add_pos_of_nonneg_of_pos ht.1 one_pos
  have hu : ContinuousOn u (Set.Icc 0 T) :=
    hf.div (continuous_id'.add continuous_const).continuousOn (fun t ht => (hp t ht).ne')
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT) hu
  have hneg : u t < 0 :=
    lt_of_le_of_lt (hmin ⟨hT,le_rfl⟩) (div_neg_of_neg_of_pos hbad (hp T ⟨hT, le_rfl⟩))
  have ht0 : 0 < t := by
    refine ht.1.lt_of_ne ?_
    rintro rfl
    simp [u,h0] at hneg
  obtain ⟨z,hz,hdz⟩ := hd t ht0 ht.2
  have hz' : z ≤ u t := by
    apply le_of_tendsto hdz.tendsto_slope_zero_left
    filter_upwards [eventually_mem_nhdsWithin,
      (lt_mem_nhds (neg_lt_zero.mpr ht0)).filter_mono nhdsWithin_le_nhds] with r hr hr'
    have hr0 : r < 0 := hr
    have htr : t+r ∈ Set.Icc 0 T := ⟨by linarith only [hr'],by linarith only [hr0,ht.2]⟩
    have hm := (le_div_iff₀ (hp _ htr)).mp (show u t ≤ f (t+r) / (t+r+1) from hmin htr)
    have he : u t * (t+1) = f t := div_mul_cancel₀ _ (hp _ ht).ne'
    rw [smul_eq_mul,← div_eq_inv_mul, div_le_iff_of_neg hr0]
    linarith only [hm,he]
  exact hneg.not_ge (hz.trans hz')

theorem entropy_log_ratio (r : ℝ) (hr : 1 ≤ r) :
    2 * (r-1) ≤ (r+1) * Real.log r := by
  let g (t : ℝ) := (t+1+1) * Real.log (t+1) - 2 * t
  have hd (t : ℝ) (ht : 0 ≤ t) :
      ∃ z : ℝ, 0 ≤ z ∧ HasDerivAt g z t := by
    have hp : 0 < t+1 := by linarith
    have hu := (hasDerivAt_id' t).add_const 1
    have hv := (entropy_log_deriv hp).comp t hu
    refine ⟨_,?_,((hu.add_const 1).fun_mul hv).fun_sub ((hasDerivAt_id' t).const_mul 2)⟩
    simp only [one_mul,mul_one,Function.comp_apply]
    linarith only [Real.one_sub_inv_le_log_of_pos hp, mul_inv_cancel₀ hp.ne']
  have h := entropy_rising (r-1) (sub_nonneg.mpr hr) g (by simp [g])
    (fun t ht => (hd t ht.1).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht _ => hd t ht.le)
  simpa only [g,sub_add_cancel,sub_nonneg] using h

theorem entropy_sqrt_ordered {x y : ℝ} (hy : 0 < y) (hl : y ≤ x) :
    4 * (Real.sqrt x - Real.sqrt y)^2 ≤ (x-y) * (Real.log x - Real.log y) := by
  have hx := hy.trans_le hl
  have hs := Real.sqrt_pos_of_pos hy
  have hp := Real.sqrt_le_sqrt hl
  have hv := entropy_log_ratio (Real.sqrt x / Real.sqrt y) ((one_le_div hs).mpr hp)
  rw [Real.log_div (Real.sqrt_pos_of_pos hx).ne' hs.ne', Real.log_sqrt hx.le,
      Real.log_sqrt hy.le] at hv
  have he : 4 * (Real.sqrt x - Real.sqrt y) ≤ (Real.sqrt x + Real.sqrt y) *
      (Real.log x - Real.log y) := by
    field_simp at hv
    linarith only [hv]
  have ht : x-y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    nlinarith only [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  rw [ht]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hp)]

theorem entropy_sqrt_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 * (Real.sqrt x - Real.sqrt y)^2 ≤ (x-y) * (Real.log x - Real.log y) := by
  rcases le_total y x with h | h
  · exact entropy_sqrt_ordered hy h
  linarith only [entropy_sqrt_ordered hx h]

end
end IsingStability.Stopped
