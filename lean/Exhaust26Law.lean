import Exhaust26Pass
import Exhaust26Product
import Borel26Bound

/-! # The internal point process has the full Poisson law -/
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


variable (S : Schedule d J h β)

theorem borel_input (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    PoissonInput (common d) S.points :=
  S.exhaustion hd hJ hb (fun _ _ => S.box_atoms hd)

theorem borel_law [Fintype K] (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (B : K → Set (Point d)) (hm : ∀ k, MeasurableSet (B k))
    (hj : Pairwise (Function.onFun Disjoint B)) (hf : ∀ k, intensity d (B k) ≠ ⊤) :
    let X := fun ω k => ⌊(S.points ω (B k)).toReal⌋₊
    Measurable X ∧ (∀ᵐ ω ∂common d, ∀ k, S.points ω (B k) = (X ω k : ℝ≥0∞)) ∧
    (common d).map X = Measure.pi (fun k => markPoisson (intensity d (B k)).toReal) := by
  have p := S.borel_input hd hJ hb
  obtain ⟨h₁,h₂⟩ := p.product B hm hj hf
  exact ⟨h₁,ae_all_iff.mpr fun k => p.integer (hm k) (hf k),h₂⟩

end Schedule
end ClockGrid
end
end IsingStability.Stopped
