import Exhaust26Product

/-! # Disjoint families with an arbitrary index type and unrounded counts -/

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

def countLaw (r : ℝ) : Measure ℝ≥0∞ :=
  (markPoisson r).map (fun n : ℕ => (n : ℝ≥0∞))

instance countLaw_probability (r : ℝ) : IsProbabilityMeasure (countLaw r) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).aemeasurable).mpr (markPoisson_prob r)

theorem finite_counts [Fintype K] (p : PoissonInput μ M) (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (hj : Pairwise (Function.onFun Disjoint B))
    (hf : ∀ k, intensity d (B k) ≠ ⊤) :
    μ.map (fun ω k => M ω (B k)) =
      Measure.pi (fun k => countLaw (intensity d (B k)).toReal) := by
  let g (n : ℕ) : ℝ≥0∞ := n
  let F (v : K → ℕ) := fun k => g (v k)
  let ρ (k : K) := (intensity d (B k)).toReal
  have hF : Measurable F := measurable_of_countable _
  have hg : Measurable g := measurable_of_countable _
  obtain ⟨hp,ep⟩ := p.product B hm hj hf
  have hr := congrArg (fun q => Measure.map F q) ep
  rw [Measure.map_map hF hp] at hr
  have : ∀ k, SigmaFinite ((markPoisson (ρ k)).map g) :=
    fun k => inferInstanceAs (SigmaFinite (countLaw (ρ k)))
  refine (Measure.map_congr ?_).trans (hr.trans
    (Measure.pi_map_pi (μ := fun k => markPoisson (ρ k)) (f := fun _ => g)
      (fun _ => hg.aemeasurable)))
  filter_upwards [ae_all_iff.mpr (fun k => p.integer (hm k) (hf k))] with ω h
  exact funext h

/-- Equality on the coordinate sigma algebra. No simultaneous intersection of
uncountably many individual conull events is made. -/
theorem actual_product (p : PoissonInput μ M) (B : K → Set (Point d))
    (hm : ∀ k, MeasurableSet (B k)) (hj : Pairwise (Function.onFun Disjoint B))
    (hf : ∀ k, intensity d (B k) ≠ ⊤) :
    μ.map (fun ω k => M ω (B k)) =
      Measure.infinitePi (fun k => countLaw (intensity d (B k)).toReal) := by
  have he : Measurable (fun ω k => M ω (B k)) :=
    Measurable.of_eval fun k => (Measure.measurable_coe (hm k)).comp p.1
  refine ((Measure.isProjectiveLimit_infinitePi
    (fun k => countLaw (intensity d (B k)).toReal)).unique ?_).symm
  intro s
  rw [Measure.map_map s.measurable_restrict he]
  exact p.finite_counts (fun k : ↥s => B k.val) (fun k => hm _)
    (fun _ _ h => hj (fun e => h (Subtype.ext e))) (fun k => hf _)

end PoissonInput

end Schedule
end ClockGrid
end
end IsingStability.Stopped
