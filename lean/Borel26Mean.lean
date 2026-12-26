import Borel26Moment

/-! # Mean measure and the Campbell identity without boundedness assumptions -/

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {K I : Type}

namespace Schedule

namespace PoissonInput
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)}

theorem mean (p : PoissonInput μ M) {A : Set (Point d)} (hm : MeasurableSet A) :
    (∫⁻ ω, M ω A ∂μ) = intensity d A := by
  by_cases hf : intensity d A ≠ ⊤
  · exact p.mean_finite hm hf
  refine le_antisymm (by rw [not_ne_iff.mp hf]; exact le_top)
    (le_of_tendsto (trunc_limit A _ (intensity_zero d)) (Eventually.of_forall fun n => ?_))
  have htr : intensity d (trunc A n) ≠ ⊤ :=
    ne_top_of_le_ne_top (cellBox_finite d n (horizon n)) (measure_mono Set.inter_subset_right)
  rw [← p.mean_finite (trunc_meas hm n) htr]
  exact lintegral_mono fun _ => measure_mono Set.inter_subset_left

theorem mean_measure (p : PoissonInput μ M) : μ.bind M = intensity d :=
  Measure.ext fun _ hs => (Measure.bind_apply hs p.1.aemeasurable).trans (p.mean hs)

theorem campbell (p : PoissonInput μ M) {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ x, f x ∂M ω ∂μ) = ∫⁻ x, f x ∂intensity d := by
  rw [← Measure.lintegral_bind p.1.aemeasurable hf.aemeasurable,p.mean_measure]
end PoissonInput

end Schedule
end ClockGrid
end
end IsingStability.Stopped
