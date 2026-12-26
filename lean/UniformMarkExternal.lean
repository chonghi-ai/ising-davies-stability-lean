import UniformMarkSampleWindow
import ProjectClockCube

/-! # A finite-observation test on a prescribed external probability space -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ) (J h β : ℝ) (C : ℝ → Ω → Bool → Bool)

/-- A prescribed process is tested through observations of real marks and spin updates.
The agreement with C is required only at the centre, at each fixed t and R. -/
def External : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ R : ℕ, 1 ≤ R →
    ∃ X : Observer Ω (ClockCube d R),
      X.Sample μ (torusProb J h β) (torusDepth (clockCentre d R)) (R+1) t ∧
      ∀ᵐ ω ∂μ, ∀ b, X.ends ω b (clockCentre d R) = C t ω b

def disagreement (t : ℝ) : ℝ := (μ {ω | C t ω true ≠ C t ω false}).toReal

variable [IsProbabilityMeasure μ] (hX : External μ d J h β C)

include hX in
theorem external_input : Input d J h β (disagreement μ C) := by
  intro t ht R hR
  obtain ⟨X,he,ha⟩ := hX t ht R hR
  have hw := X.window μ _ (heatThresholds_one _) (heatThresholds_bounds _ (torusProb_mem J h β))
    (clockCentre d R) he (heatThresholds_mem _)
  have hg : X.gap (clockCentre d R) =ᵐ[μ] {ω | C t ω true ≠ C t ω false} := by
    filter_upwards [ha] with ω hω
    simp [Observer.gap,hω]
  rw [measure_congr hg] at hw
  exact hw

include hX in
theorem external_identification (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 ≤ t) :
    disagreement μ C t = uInfinity d J h β t :=
  identification hd J h β hJ hβ _ (external_input μ d J h β C hX) t ht

include hX in
theorem external_probability (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (t : ℝ) (ht : 0 ≤ t) :
    μ {ω | C t ω true ≠ C t ω false} = ENNReal.ofReal (uInfinity d J h β t) := by
  rw [← external_identification μ d J h β C hX hd hJ hβ t ht,disagreement,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

include hX in
theorem external_agree {Ω' : Type} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (D : ℝ → Ω' → Bool → Bool) (hY : External ν d J h β D)
    (hd : 0 < d) (hJ : 0 ≤ J) (hβ : 0 ≤ β) (t : ℝ) (ht : 0 ≤ t) :
    μ {ω | C t ω true ≠ C t ω false} = ν {ω | D t ω true ≠ D t ω false} :=
  (external_probability μ d J h β C hX hd hJ hβ t ht).trans
    (external_probability ν d J h β D hY hd hJ hβ t ht).symm

end UniformMark
end
end IsingStability.Stopped
