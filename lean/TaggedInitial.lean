import TaggedContinuous
import VolterraComparison

/-!
# Initial averages of the source term

For a short time interval the integrand lies between two nearby
constants. Integrating these two bounds and dividing by the length
gives the limit from the right used to test a proposed coefficient.
-/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open Filter Topology

theorem tagged_nonneg (T : ℝ) (hT : 0 ≤ T) (q : ℝ → ℝ) (hq : Continuous q)
    (hp : ∀ t, 0 ≤ q t) : 0 ≤ taggedIntegral T q := by
  have h := (hasTaggedIntegral_const T (0:ℝ)).mono_real
    (continuous_hasTaggedIntegral q hq T hT) hT (fun t _ => hp t)
  simpa using h

theorem tagged_initial (q : ℝ → ℝ) (hq : Continuous q) :
    Tendsto (fun t => taggedIntegral t q / t) (𝓝[>] (0 : ℝ)) (𝓝 (q 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuous_iff.mp hq 0 _ (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hs (s : ℝ) (h : s ∈ Set.Icc 0 t) : q 0 - ε/2 ≤ q s ∧ q s ≤ q 0 + ε/2 := by
    have hb : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h.1]
      exact h.2.trans_lt ht.2
    have he := hc s hb
    rw [Real.dist_eq,abs_lt] at he
    constructor <;> linarith only [he.1,he.2]
  have hi := continuous_hasTaggedIntegral q hq t ht.1.le
  have hl := (hasTaggedIntegral_const t (q 0 - ε/2)).mono_real hi ht.1.le
    (fun s h => (hs s h).1)
  have hu := hi.mono_real (hasTaggedIntegral_const t (q 0 + ε/2)) ht.1.le
    (fun s h => (hs s h).2)
  rw [smul_eq_mul, mul_comm, ← le_div_iff₀ ht.1] at hl
  rw [smul_eq_mul, mul_comm, ← div_le_iff₀ ht.1] at hu
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hl,hu,hε]

end
end IsingStability.Stopped
