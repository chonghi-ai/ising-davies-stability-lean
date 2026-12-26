import ScalarBarrier
import SwitchBudget

/-!
# An integrating factor for left difference bounds

Use a terminally normalized factor so that the forcing keeps its
exponential discount. No assertion on differentiability of f is needed.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
open Filter Topology
noncomputable section

def decayKernel (α T s : ℝ) := Real.exp (-α * (T-s))

theorem decayKernel_deriv (α T t : ℝ) :
    HasDerivAt (decayKernel α T) (α * decayKernel α T t) t := by
  have h : HasDerivAt (fun x => Real.exp (-α * x)) (Real.exp (-α * (T-t)) * -α) (T-t) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, mul_comm (-α)] using
      (hasDerivAt_exp_smul_const (-α) (T-t))
  apply (h.scomp t ((hasDerivAt_id' t).const_sub T)).congr_deriv
  rw [smul_eq_mul, decayKernel]
  ring

theorem decayKernel_cont (α T : ℝ) : Continuous (decayKernel α T) :=
  continuous_iff_continuousAt.mpr fun t => (decayKernel_deriv α T t).continuousAt

theorem damped_weight (α T t : ℝ) (f : ℝ → ℝ) (b : ℝ)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f t - f (t-r) ≤ r * (b - α * f t + ε)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      decayKernel α T t * f t - decayKernel α T (t-r) * f (t-r) ≤
        r * (decayKernel α T t * b + ε) := by
  let w := decayKernel α T
  have hw : 0 < w t := Real.exp_pos _
  let η := (ε/2) / w t
  have hη : 0 < η := div_pos (half_pos hε) hw
  have hd : HasDerivAt (fun r => w t - w (t-r)) (α * w t) (0 : ℝ) := by
    have hh := (decayKernel_deriv α T t).comp_of_eq (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_sub t) (sub_zero t).symm
    simpa [Function.comp_def, w] using hh.const_sub (w t)
  have hl : Tendsto (fun r : ℝ => (w t - w (t-r)) / r) (𝓝[>] 0) (𝓝 (α * w t)) := by
    simpa only [zero_add, sub_zero, sub_self, smul_eq_mul, ← div_eq_inv_mul] using
      hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have hc : Tendsto (fun r : ℝ => w (t-r)) (𝓝[>] 0) (𝓝 (w t)) := by
    have hh : Continuous (fun r : ℝ => w (t-r)) :=
      (decayKernel_cont α T).comp (continuous_const.sub continuous_id')
    simpa only [sub_zero] using (hh.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hlim := (hl.mul_const (f t)).add (hc.mul_const (b - α * f t + η))
  have hlt : α * w t * f t + w t * (b - α * f t + η) < w t * b + ε := by
    have he : w t * η = ε/2 := mul_div_cancel₀ _ hw.ne'
    linarith only [he, hε]
  filter_upwards [hlim.eventually (gt_mem_nhds hlt), hb η hη, eventually_mem_nhdsWithin]
    with r hr hs hp
  have hr0 : 0 < r := hp
  change (w t - w (t-r)) / r * f t + w (t-r) * (b - α * f t + η) < w t * b + ε at hr
  rw [div_mul_eq_mul_div, div_add' _ _ _ hr0.ne', div_lt_iff₀ hr0] at hr
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ w (t-r) from (Real.exp_pos _).le)
  change w t * f t - w (t-r) * f (t-r) ≤ r * (w t * b + ε)
  linarith only [hr, hm]

theorem damped_decay (α T : ℝ) (hT : 0 ≤ T) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∀ t : ℝ, 0 < t → t ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f t - f (t-r) ≤ r * (0 - α * f t + ε)) :
    f T ≤ Real.exp (-α*T) * f 0 := by
  have hl := backward_barrier T hT (fun s => decayKernel α T s * f s)
    (fun _ => decayKernel α T 0 * f 0) (fun _ => 0)
    ((decayKernel_cont _ _).mul hf) (fun _ => hasDerivAt_const _ _) le_rfl
    (fun t ht hle ε he => by
      simpa only [mul_zero] using damped_weight α T t f 0 (hb t ht hle) ε he)
  simpa [decayKernel] using hl

end
end IsingStability.Stopped
