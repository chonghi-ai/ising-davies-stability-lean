import Borel26Intensity

/-! # Stabilization of events and continuity of Poisson atom probabilities -/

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

theorem measure_eventually (μ : Measure Ω) (A : ℕ → Set Ω) (B C : Set Ω)
    (ha : ∀ i, MeasurableSet (A i)) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (hf : μ C ≠ ⊤) (hs : ∀ i, A i ⊆ C) (he : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∈ A i ↔ ω ∈ B) :
    Tendsto (fun i => μ (A i)) atTop (𝓝 (μ B)) := by
  classical
  have h : Tendsto (fun i => ∫⁻ x, (A i).indicator 1 x ∂μ) atTop
      (𝓝 (∫⁻ x, B.indicator 1 x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (C.indicator 1)
      (fun i => measurable_one.indicator (ha i))
      (fun i => Eventually.of_forall (Set.indicator_le_indicator_of_subset (hs i)
        (by exact fun _ => bot_le))) ?_ ?_
    · rwa [lintegral_indicator_one hc]
    filter_upwards [he] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with i hi
    simp [Set.indicator,hi]
  rw [lintegral_indicator_one hb] at h
  exact h.congr (fun i => lintegral_indicator_one (ha i))

theorem poisson_tendsto [Fintype K] (f : ℕ → K → ℝ≥0∞) (g : K → ℝ≥0∞)
    (hf : ∀ k, Tendsto (fun i => f i k) atTop (𝓝 (g k))) (hg : ∀ k, g k ≠ ⊤) (c : K → ℕ) :
    Tendsto (fun i => ∏ k, ENNReal.ofReal (poissonWeight (f i k).toReal (c k))) atTop
      (𝓝 (∏ k, ENNReal.ofReal (poissonWeight (g k).toReal (c k)))) := by
  refine ENNReal.tendsto_finsetProd_of_ne_top
    (f := fun k i => ENNReal.ofReal (poissonWeight (f i k).toReal (c k)))
    Finset.univ (fun k _ => ENNReal.tendsto_ofReal ?_) (fun _ _ => ENNReal.ofReal_ne_top)
  have h : Continuous (fun x => poissonWeight x (c k)) := by
    unfold poissonWeight
    fun_prop
  exact (h.tendsto _).comp ((ENNReal.tendsto_toReal (hg k)).comp (hf k))

end Schedule
end ClockGrid
end
end IsingStability.Stopped
