import UniformMarkExternal
import ThermoConverse

/-! # Lemma 6.1 and Corollary 6.2 for a prescribed real-mark observer -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
variable {d : ℕ} {J h β : ℝ} {R : ℕ}


variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (hd : 0 < d) (J h β : ℝ) (hJ : 0 ≤ J) (hb : 0 ≤ β)
  (C : ℝ → Ω → Bool → Bool) (he : UniformMark.External μ d J h β C)

include hd hJ hb he
theorem external_window (t : ℝ) (ht : 0 ≤ t) (R : ℕ) (hR : 1 ≤ R)
    (b : ℕ) (hsize : 2*R+3 ≤ b) :
    |uTorus d b (by omega) J h β t - UniformMark.disagreement μ C t| ≤ speedTheta d R t ∧
    Tendsto (sideGap d J h β t) atTop (𝓝 (UniformMark.disagreement μ C t)) :=
  marked_fixed_time hd J h β hJ hb _ ((UniformMark.input_iff_marked _ _ _ _ _).mp
    (UniformMark.external_input μ d J h β C he)) t ht R hR b hsize

theorem external_iff_stable (κ : ℝ) (hk : 0 ≤ κ) :
    GapRelaxation (UniformMark.disagreement μ C) ↔ StableForAllBudgets d J h β κ := by
  rw [← limit_relaxation_iff_stable hd J h β κ hk (torus_pair_comparison hd J h β hJ hb) hJ hb]
  have hg := UniformMark.external_identification μ d J h β C he hd hJ hb
  constructor <;> rintro ⟨A,c,hA,hc,hq⟩ <;> refine ⟨A,c,hA,hc,fun t ht => ?_⟩
  · rw [← hg t ht]
    exact hq t ht
  · rw [hg t ht]
    exact hq t ht

end ClockGrid
end
end IsingStability.Stopped
