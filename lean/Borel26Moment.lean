import Exhaust26Product
import PoissonMoment

/-! # Factorial moments of the actual Borel counts -/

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

theorem count_integral (p : PoissonInput μ M) {A : Set (Point d)} (hm : MeasurableSet A)
    (hf : intensity d A ≠ ⊤) (g : ℕ → ℝ≥0∞) :
    (∫⁻ ω, g ⌊(M ω A).toReal⌋₊ ∂μ) =
      ∑' n, g n * ENNReal.ofReal (poissonWeight (intensity d A).toReal n) := by
  let D (n : ℕ) := {ω | M ω A = n}
  have hd (n : ℕ) : MeasurableSet (D n) :=
    (((Measure.measurable_coe hm).comp p.1).eq_const _).setOf
  have he (n : ℕ) : μ (D n) = ENNReal.ofReal (poissonWeight (intensity d A).toReal n) := by
    simpa [D] using p.2 Unit (fun _ => A) (fun _ => hm)
      (fun i j h => False.elim (h (Subsingleton.elim i j))) (fun _ => hf) (fun _ => n)
  let F (n : ℕ) := (D n).indicator (fun _ => g n)
  have hs (n : ℕ) : AEMeasurable (F n) μ := (measurable_const.indicator (hd n)).aemeasurable
  have hi (n : ℕ) : (∫⁻ ω, F n ω ∂μ) = g n * ENNReal.ofReal (poissonWeight (intensity d A).toReal n) := by
    rw [lintegral_indicator_const (hd n),he]
  simp_rw [← hi]
  rw [← lintegral_tsum hs]
  apply lintegral_congr_ae
  filter_upwards [p.integer hm hf] with ω hω
  rw [tsum_eq_single ⌊(M ω A).toReal⌋₊]
  · exact (Set.indicator_of_mem (show ω ∈ D ⌊(M ω A).toReal⌋₊ from hω) (fun _ => g ⌊(M ω A).toReal⌋₊)).symm
  intro n hn
  apply Set.indicator_of_notMem
  intro h
  exact hn (Nat.cast_injective (R := ℝ≥0∞) ((show M ω A = ↑n from h).symm.trans hω))

theorem factorial_moment (p : PoissonInput μ M) {A : Set (Point d)} (hm : MeasurableSet A)
    (hf : intensity d A ≠ ⊤) (j : ℕ) :
    (∫⁻ ω, (Nat.choose ⌊(M ω A).toReal⌋₊ j : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal ((intensity d A).toReal ^ j / (j.factorial : ℝ)) := by
  have hc := poisson_choose (intensity d A).toReal j
  rw [p.count_integral hm hf (fun n => (n.choose j : ℝ≥0∞)),← hc.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg _ hc.summable]
  · apply tsum_congr
    intro i
    rw [ENNReal.ofReal_mul (poisson_weight_nonneg _ ENNReal.toReal_nonneg _),
      ENNReal.ofReal_natCast,mul_comm]
  intro i
  exact mul_nonneg (poisson_weight_nonneg _ ENNReal.toReal_nonneg _) (Nat.cast_nonneg _)

theorem mean_finite (p : PoissonInput μ M) {A : Set (Point d)} (hm : MeasurableSet A)
    (hf : intensity d A ≠ ⊤) :
    (∫⁻ ω, M ω A ∂μ) = intensity d A := by
  refine (lintegral_congr_ae (p.integer hm hf)).trans ?_
  simpa only [Nat.choose_one_right,pow_one,Nat.factorial_one,Nat.cast_one,div_one,
    ENNReal.ofReal_toReal hf] using p.factorial_moment hm hf 1
end PoissonInput

end Schedule
end ClockGrid
end
end IsingStability.Stopped
