import TaggedIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A norm estimate for arbitrary tagged sums and the fundamental theorem

For a cell [a,b] with tag u subtract the affine map with slope f u
from the primitive. Bound the increment of the remainder by the
oscillation of f times the cell length. Telescope over all cells.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F f : ℝ → Y} {T : ℝ}

theorem cell_remainder {a b u c : ℝ} (hab : a ≤ b)
    (hd : ∀ s : ℝ, HasDerivAt F (f s) s)
    (ho : ∀ x ∈ Set.Icc a b, ‖f x - f u‖ ≤ c) :
    ‖(b-a) • f u - (F b - F a)‖ ≤ c * (b-a) := by
  have h : ∀ x ∈ Set.Icc a b, HasDerivWithinAt
      (fun s => F s - s • f u) (f x - f u) (Set.Icc a b) x := by
    intro x _
    have hm := (hasDerivAt_id' x).smul_const (f u)
    rw [one_smul] at hm
    exact ((hd x).sub hm).hasDerivWithinAt
  have hr := norm_image_sub_le_of_norm_deriv_le_segment' h
    (fun x hx => ho x ⟨hx.1, hx.2.le⟩) b (Set.right_mem_Icc.mpr hab)
  rw [norm_sub_rev, sub_smul, show F b - F a - (b • f u - a • f u) =
    (F b - b • f u) - (F a - a • f u) by abel]
  exact hr

/-- A uniform modulus for the derivative gives a mesh-independent constant. -/
theorem tagged_error (hd : ∀ s : ℝ, HasDerivAt F (f s) s)
    (P : TaggedPartition T) {δ c : ℝ} (hf : Fine P δ)
    (ho : ∀ x ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T,
      dist x u < δ → dist (f x) (f u) < c) :
    ‖taggedSum P f - (F T - F 0)‖ ≤ c*T := by
  have telescopes : ∑ i ∈ Finset.range P.n, (F (P.node (i+1)) - F (P.node i)) =
      F T - F 0 := by
    rw [Finset.sum_range_sub (fun i => F (P.node i)), P.start, P.stop]
  rw [taggedSum, ← telescopes, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  conv_rhs => rw [← partition_length P, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hn := Finset.mem_range.mp hi
  obtain ⟨ha,hab,hb⟩ := partition_cell P i hn
  obtain ⟨hu,hv⟩ := P.tag_mem i hn
  apply cell_remainder hab hd
  intro x hx
  have hu' : P.tag i ∈ Set.Icc 0 T := ⟨ha.trans hu, hv.trans hb⟩
  have hx' : x ∈ Set.Icc 0 T := ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hdist : dist x (P.tag i) < δ := by
    rw [Real.dist_eq, abs_lt]
    have hh := hf i hn
    constructor <;> linarith only [hh, hx.1, hx.2, hu, hv]
  rw [← dist_eq_norm]
  exact (ho _ hx' _ hu' hdist).le

/-- Norm convergence of all tagged Riemann sums to the endpoint difference. -/
theorem tagged_ftc (hT : 0 ≤ T) (hd : ∀ s : ℝ, HasDerivAt F (f s) s) (hc : Continuous f) :
    HasTaggedIntegral T f (F T - F 0) := by
  intro ε hε
  have hp : 0 < T+1 := by linarith
  have hcp : 0 < ε/(T+1) := div_pos hε hp
  obtain ⟨δ,hδ,ho⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (hc.continuousOn (s := Set.Icc 0 T))) _ hcp
  refine ⟨δ,hδ,fun P hf => lt_of_le_of_lt (tagged_error hd P hf ho) ?_⟩
  calc
    ε / (T+1) * T < ε / (T+1) * (T+1) :=
      mul_lt_mul_of_pos_left (lt_add_one T) hcp
    _ = ε := div_mul_cancel₀ ε hp.ne'

theorem primitive_integral (hT : 0 ≤ T) (hd : ∀ s : ℝ, HasDerivAt F (f s) s)
    (hc : Continuous f) :
    taggedIntegral T f = F T - F 0 :=
  (tagged_ftc hT hd hc).integral_eq hT

end
end IsingStability.Stopped
