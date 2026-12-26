import Lemma45
import TaggedMaps

/-!
# Testing tagged integrals against matrices

Take the trace pairing without choosing a norm on matrices. For a bound
by an integrated flux, first compare sums on the same tagged partition
and then pass to the limit along right endpoint partitions.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter

/-- The trace pairing on entry coordinates is continuous and real-linear. -/
def traceTestCLM {U : Type} [Fintype U] (A : Block U) : EntryFlow.Coords U →L[ℝ] ℂ where
  toFun x := ∑ i : U, ∑ j : U, x (i, j) * A j i
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]
  cont := by
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply (i, j)).mul continuous_const

theorem hasIntegral_trace_test {U : Type} [Fintype U] {T : ℝ} {f : ℝ → Block U} {z : Block U}
    (h : HasTaggedIntegral T (fun t => EntryFlow.encode (f t)) (EntryFlow.encode z))
    (A : Block U) :
    HasTaggedIntegral T (fun t => matrixTrace _ (f t * A)) (matrixTrace _ (z * A)) :=
  h.map (traceTestCLM A)

theorem HasTaggedIntegral.sub {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} {f g : ℝ → Y} {z w : Y}
    (hf : HasTaggedIntegral T f z) (hg : HasTaggedIntegral T g w) :
    HasTaggedIntegral T (fun t => f t - g t) (z - w) := by
  intro ε he
  obtain ⟨δ, hd, hf'⟩ := hf _ (half_pos he)
  obtain ⟨η, hh, hg'⟩ := hg _ (half_pos he)
  refine ⟨min δ η, lt_min hd hh, fun P hP => ?_⟩
  have h₁ := hf' P (fun i hi => lt_of_lt_of_le (hP i hi) (min_le_left _ _))
  have h₂ := hg' P (fun i hi => lt_of_lt_of_le (hP i hi) (min_le_right _ _))
  have hs : taggedSum P (fun t => f t - g t) = taggedSum P f - taggedSum P g := by
    simp only [taggedSum, smul_sub, Finset.sum_sub_distrib]
  rw [hs, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

theorem taggedSum_norm_flux {T : ℝ} (P : TaggedPartition T) {f g : ℝ → ℂ} (B : ℝ)
    (hb : ∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ (g s).re * B) :
    ‖taggedSum P f‖ ≤ (taggedSum P g).re * B := by
  unfold taggedSum
  rw [Complex.re_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hw := sub_nonneg.mpr (partition_cell P i hi').2.1
  rw [norm_smul, Real.norm_of_nonneg hw, Complex.smul_re, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ (partition_tag P i hi')) hw

/-- The pointwise estimate alone suffices, including at time zero. -/
theorem integral_norm_flux {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℂ} {z w : ℂ}
    (hf : HasTaggedIntegral T f z) (hg : HasTaggedIntegral T g w) (B : ℝ)
    (hb : ∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ (g s).re * B) : ‖z‖ ≤ w.re * B := by
  have hr : Tendsto (fun n => (rightSum T g n).re) atTop (nhds w.re) :=
    (Complex.continuous_re.tendsto w).comp (hg.tendsto_right hT)
  refine le_of_tendsto_of_tendsto (hf.tendsto_right hT).norm (hr.mul_const B) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← taggedSum_right hT n hn, ← taggedSum_right hT n hn]
  exact taggedSum_norm_flux _ B hb

end
end IsingStability.Stopped
