import Reverse26Code

/-! # Determining the entire count code from the disjoint count law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal
open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {K I : Type}
namespace Schedule


namespace PoissonInput
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : Ω → Measure (Point d)}
    {N : Ω' → Measure (Point d)}

theorem code_finite (p : PoissonInput μ M) : ∀ᵐ ω ∂μ, ∀ i, code (M ω) i ≠ ⊤ := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [p.integer (test_meas i) (test_small i)] with ω h
  exact h.trans_ne (ENNReal.natCast_ne_top _)

theorem code_law (p : PoissonInput μ M) (q : PoissonInput ν N) :
    μ.map (code ∘ M) = ν.map (code ∘ N) := by
  have hp := (code_measurable d).comp p.1
  have hq := (code_measurable d).comp q.1
  let F (s : Finset (Index d)) := (μ.map (code ∘ M)).map (s.restrict (π := fun _ => ℝ≥0∞))
  have h₁ : IsProjectiveLimit (μ.map (code ∘ M)) F := fun _ => rfl
  apply h₁.unique
  intro s
  unfold F
  rw [Measure.map_map s.measurable_restrict hq,Measure.map_map s.measurable_restrict hp]
  exact q.tests p (fun i : ↥s => test i.val) (fun _ => test_meas _) (fun _ => test_small _)
end PoissonInput

end Schedule
end ClockGrid
end
end IsingStability.Stopped
