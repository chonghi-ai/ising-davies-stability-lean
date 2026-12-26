import TaggedContinuous
import ScalarBarrier

/-!
# Integrating an upper bound on backward increments

On each cell translate its left endpoint to zero. An affine barrier
with slope given by the tagged value plus an oscillation allowance
controls the increment. Telescoping eliminates all interior nodes.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

variable {T : ℝ} {f b : ℝ → ℝ}

theorem backward_cell (hf : Continuous f)
    (hb : ∀ t : ℝ, 0 < t → t ≤ T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), f t - f (t-h) ≤ h * (b t + ε))
    {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T)
    (hc : ∀ s ∈ Set.Icc x y, b s ≤ c) :
    f y - f x ≤ (y-x) * c := by
  have h := backward_barrier (y-x) (sub_nonneg.mpr hxy)
    (fun t => f (x+t)) (fun t => f x + t*c) (fun _ => c)
    (hf.comp (continuous_const.add continuous_id'))
    (fun t => by simpa using ((hasDerivAt_id' t).mul_const c).const_add (f x))
    (by simp)
    (by
      intro t ht hty ε hε
      have ha : x + t ≤ y := by linarith only [hty]
      have hd := hc (x+t) ⟨le_add_of_nonneg_right ht.le,ha⟩
      filter_upwards [hb (x+t) (add_pos_of_nonneg_of_pos hx ht) (ha.trans hy) ε hε,
        eventually_mem_nhdsWithin] with h hh hp
      rw [← add_sub_assoc]
      exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl)
        (le_of_lt (show 0 < h from hp))))
  rw [add_sub_cancel] at h
  exact sub_le_iff_le_add'.mpr h

theorem backward_taggedSum (hf : Continuous f)
    (hb : ∀ t : ℝ, 0 < t → t ≤ T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), f t - f (t-h) ≤ h * (b t + ε))
    (P : TaggedPartition T) {δ c : ℝ} (hp : Fine P δ)
    (ho : ∀ x ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T,
      dist x u < δ → dist (b x) (b u) < c) :
    f T - f 0 ≤ taggedSum P b + T*c := by
  have hs : ∑ i ∈ Finset.range P.n, (f (P.node (i+1)) - f (P.node i)) =
      f T - f 0 := by
    rw [Finset.sum_range_sub (fun i => f (P.node i)), P.start, P.stop]
  rw [← hs, taggedSum]
  conv_rhs => rhs; rw [← partition_length P, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hn := Finset.mem_range.mp hi
  obtain ⟨ha,hab,hb'⟩ := partition_cell P i hn
  obtain ⟨hu,hv⟩ := P.tag_mem i hn
  rw [smul_eq_mul, ← mul_add]
  apply backward_cell hf hb ha hab hb'
  intro x hx
  have hx' : x ∈ Set.Icc 0 T := ⟨ha.trans hx.1, hx.2.trans hb'⟩
  have hdist : dist x (P.tag i) < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hp i hn,hx.1,hx.2,hu,hv]
  have he := ho x hx' _ (partition_tag P i hn) hdist
  rw [Real.dist_eq, abs_lt] at he
  exact sub_le_iff_le_add'.mp he.2.le

/-- A continuous upper bound on backward increments gives the integrated
inequality. No derivative of f is required. -/
theorem backward_tagged (T : ℝ) (hT : 0 ≤ T) (f b : ℝ → ℝ)
    (hf : Continuous f) (hc : Continuous b)
    (hb : ∀ t : ℝ, 0 < t → t ≤ T → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), f t - f (t-h) ≤ h * (b t + ε)) :
    f T ≤ f 0 + taggedIntegral T b := by
  by_contra! hbad
  let ε := (f T - (f 0 + taggedIntegral T b)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hbad)
  have ht : 0 < T+1 := by linarith
  have he := div_pos hε ht
  obtain ⟨δ,hδ,ho⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.continuousOn (s := Set.Icc 0 T))) _ he
  obtain ⟨η,hη,hi⟩ := continuous_hasTaggedIntegral b hc T hT ε hε
  obtain ⟨P,hp⟩ := fine_exists hT (lt_min hδ hη)
  have h₁ := backward_taggedSum hf hb P
    (fun i h => (hp i h).trans_le (min_le_left _ _)) ho
  have h₂ := hi P (fun i h => (hp i h).trans_le (min_le_right _ _))
  rw [Real.norm_eq_abs,abs_lt] at h₂
  have h₃ : T*(ε/(T+1)) < ε := by
    calc
      _ < (T+1) * (ε / (T+1)) := mul_lt_mul_of_pos_right (lt_add_one T) he
      _ = ε := mul_div_cancel₀ ε ht.ne'
  have heq : 2*ε = f T - (f 0 + taggedIntegral T b) := by unfold ε; ring
  linarith only [h₁,h₂.2,h₃,heq]

end
end IsingStability.Stopped
