import Borel26Mean

/-! # Stability in symmetric-difference intensity for arbitrary measurable tests -/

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

open scoped symmDiff
namespace PoissonInput
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Ω → Measure (Point d)}

theorem hit_le (p : PoissonInput μ M) {A : Set (Point d)} (ha : MeasurableSet A) :
    μ {ω | M ω A ≠ 0} ≤ intensity d A := by
  by_cases hf : intensity d A ≠ ⊤
  · have hd : MeasurableSet {ω | M ω A ≠ 0} :=
      (((Measure.measurable_coe ha).comp p.1).eq_const 0).setOf.compl
    rw [← lintegral_indicator_one hd,← p.mean ha]
    apply lintegral_mono_ae
    filter_upwards [p.integer ha hf] with ω he
    by_cases h : M ω A = 0
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | M ω A ≠ 0} from fun hn => hn h)]
      exact bot_le
    rw [Set.indicator_of_mem (show ω ∈ {ω | M ω A ≠ 0} from h),Pi.one_apply]
    generalize ⌊(M ω A).toReal⌋₊ = n at he
    rw [he] at h ⊢
    have hn : n ≠ 0 := fun h' => h (by rw [h',Nat.cast_zero])
    exact_mod_cast Nat.pos_of_ne_zero hn
  rw [not_ne_iff.mp hf]
  exact le_top

theorem discrepancy (p : PoissonInput μ M) {A B : Set (Point d)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ {ω | M ω A ≠ M ω B} ≤ intensity d (A ∆ B) := by
  refine (measure_mono ?_).trans (p.hit_le (ha.symmDiff hb))
  intro ω hω hz
  exact hω (measure_congr (measure_symmDiff_eq_zero_iff.mp hz))

theorem family_discrepancy [Fintype K] (p : PoissonInput μ M)
    {A B : K → Set (Point d)} (ha : ∀ k, MeasurableSet (A k)) (hb : ∀ k, MeasurableSet (B k)) :
    μ {ω | ∃ k, M ω (A k) ≠ M ω (B k)} ≤ intensity d (⋃ k, A k ∆ B k) := by
  refine (measure_mono ?_).trans (p.hit_le (MeasurableSet.iUnion fun k => (ha k).symmDiff (hb k)))
  rintro ω ⟨k,hk⟩ hz
  exact hk (measure_congr (measure_symmDiff_eq_zero_iff.mp
    (measure_mono_null (Set.subset_iUnion (fun k => A k ∆ B k) k) hz)))
end PoissonInput

end Schedule
end ClockGrid
end
end IsingStability.Stopped
