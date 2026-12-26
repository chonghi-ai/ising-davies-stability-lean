import HeatOrder

/-!
# A scalar drift proof of the influence estimate

For ordered configurations, the total spin difference equals twice
the Hamming distance. The sum of the absolute differences of the
refresh probabilities controls the generator on this one observable.
-/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V]

def netSpin (V : Type) [Fintype V] : Spin V → ℝ := ∑ i, spinObs i

omit [DecidableEq V] in
theorem netSpin_diff {x y : Spin V} (hxy : x ≤ y) :
    netSpin V y - netSpin V x =
      2 * ∑ i, (if y i ≠ x i then (1:ℝ) else 0) := by
  simp only [netSpin, Finset.sum_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ordered_spin_indicator hxy]
  ring

variable (p : V → Spin V → ℝ) (θ : ℝ)

def TotalInfluence : Prop := ∀ x y : Spin V,
  (∑ i, |p i y - p i x|) ≤ θ * ∑ i, (if y i ≠ x i then (1:ℝ) else 0)

theorem netSpin_generator (x : Spin V) :
    heatQ p (netSpin V) x = (∑ i, (2*p i x - 1)) - netSpin V x := by
  simp only [netSpin, map_sum, Finset.sum_apply, heatQ_spin,Finset.sum_sub_distrib]

theorem netSpin_drift (hi : TotalInfluence p θ) :
    Monotone (-(1-θ) • netSpin V - heatQ p (netSpin V)) := by
  intro x y hxy
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,netSpin_generator]
  have h : (∑ i, (2*p i y - 1)) - (∑ i, (2*p i x - 1)) ≤
      θ * (netSpin V y - netSpin V x) := by
    rw [netSpin_diff hxy, mul_left_comm θ, ← Finset.sum_sub_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hi x y) (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [le_abs_self (p i y - p i x)]
  linarith only [h]

theorem netSpin_contrast (t : ℝ) :
    spinContrast p t (netSpin V) = ∑ i, heatGap p t i := by
  rw [netSpin,map_sum]
  rfl

theorem netSpin_start : spinContrast p 0 (netSpin V) = Fintype.card V := by
  simp [netSpin_contrast,heatGap_zero]

theorem netSpin_decay (hp : ∀ i x, p i x ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, Monotone (p i))
    (hi : TotalInfluence p θ) (T : ℝ) (hT : 0 ≤ T) :
    spinContrast p T (netSpin V) ≤ (Fintype.card V : ℝ) * Real.exp (-(1-θ)*T) := by
  let f := fun t => spinContrast p t (netSpin V)
  have hd := spinContrast_deriv p (netSpin V)
  rw [mul_comm, ← netSpin_start p]
  apply damped_decay (1-θ) T hT f (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
  intro t ht _ ε hε
  have h := spinContrast_nonneg p hp hm t ht.le _ (netSpin_drift p θ hi)
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg, neg_mul, ← zero_sub] at h
  have hb : HasDerivAt (fun r => f t - f (t-r)) (spinContrast p t (heatQ p (netSpin V))) 0 := by
    have hu := (hd t).comp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub t) (sub_zero t).symm
    simpa [Function.comp_def,f] using hu.const_sub (f t)
  have hs : Tendsto (fun r : ℝ => (f t - f (t-r))/r) (𝓝[>] 0)
      (𝓝 (spinContrast p t (heatQ p (netSpin V)))) := by
    simpa only [zero_add,sub_zero,sub_self,smul_eq_mul,← div_eq_inv_mul] using
      hb.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [hs.eventually (gt_mem_nhds (lt_add_of_le_of_pos h hε)),
    eventually_mem_nhdsWithin] with r hr hpos
  rw [mul_comm]
  exact (div_le_iff₀ (show 0 < r from hpos)).mp hr.le

end
end IsingStability.Stopped

