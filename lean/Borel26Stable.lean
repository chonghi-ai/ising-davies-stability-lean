import Borel26Tend
import Borel26Family

/-! # Stabilization on locally finite configurations and their bounded observations -/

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

theorem point_dirac_congr {x : Point d} {A B : Set (Point d)} (h : x ∈ A ↔ x ∈ B) :
    Measure.dirac x A = Measure.dirac x B := by
  rw [Measure.dirac_apply,Measure.dirac_apply]
  by_cases ha : x ∈ A
  · rw [Set.indicator_of_mem ha,Set.indicator_of_mem (h.mp ha)]
  rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem (mt h.mpr ha)]

variable (S : Schedule d J h β)

theorem bounded_count_eventually {ω : Space d} (ht : S.Recurrent ω.1)
    (R : ℕ) (T : Span) (A : ℕ → Set (Point d)) (B : Set (Point d))
    (he : ∀ p, ∀ᶠ i in atTop, p ∈ A i ↔ p ∈ B) :
    ∀ᶠ i in atTop, S.points ω (cellBox d R T ∩ A i) = S.points ω (cellBox d R T ∩ B) := by
  have hf := S.finite_sites R ω ht origin T T.property
  have h := (hf.eventually_all (l := atTop) (p := fun k i => S.pointAt k ω ∈ A i ↔ S.pointAt k ω ∈ B)).mpr
    (fun k _ => he _)
  filter_upwards [h] with i hi
  rw [points,Measure.sum_apply_of_countable,Measure.sum_apply_of_countable]
  apply tsum_congr
  intro k
  apply point_dirac_congr
  by_cases hmem : S.pointAt k ω ∈ cellBox d R T
  · obtain ⟨h₁,x,hx,_⟩ := hmem
    exact and_congr Iff.rfl (hi k ⟨h₁,x,hx⟩)
  exact iff_of_false (fun h => hmem h.1) (fun h => hmem h.1)

variable [Fintype K]

theorem counts_meas (hd : 0 < d) (A : K → Set (Point d)) (hm : ∀ k, MeasurableSet (A k))
    (c : K → ℕ) : MeasurableSet {ω | ∀ k, S.points ω (A k) = c k} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => ((Measure.measurable_coe (hm k)).comp
    (S.points_measurable hd)) (measurableSet_singleton (c k : ℝ≥0∞))

theorem bounded_counts_tendsto (hd : 0 < d) (R : ℕ) (T : Span)
    (A : ℕ → K → Set (Point d)) (B : K → Set (Point d)) (ha : ∀ i k, MeasurableSet (A i k))
    (hb : ∀ k, MeasurableSet (B k)) (he : ∀ p, ∀ᶠ i in atTop, ∀ k, p ∈ A i k ↔ p ∈ B k)
    (c : K → ℕ) :
    Tendsto (fun i => common d {ω | ∀ k, S.points ω (cellBox d R T ∩ A i k) = c k}) atTop
      (𝓝 (common d {ω | ∀ k, S.points ω (cellBox d R T ∩ B k) = c k})) := by
  refine measure_eventually _ _ _ Set.univ
    (fun i => S.counts_meas hd _ (fun k => (cellBox_measurable _ _ _).inter (ha i k)) c)
    (S.counts_meas hd _ (fun k => (cellBox_measurable _ _ _).inter (hb k)) c)
    MeasurableSet.univ (measure_ne_top _ _) (fun _ => Set.subset_univ _) ?_
  filter_upwards [common_ae (S.recurrent_ae hd)] with ω ht
  have hh (k : K) := S.bounded_count_eventually ht R T (fun i => A i k) (B k)
    (fun p => (he p).mono fun _ h => h k)
  filter_upwards [eventually_all.mpr hh] with i hi
  exact forall_congr' fun k => by rw [hi k]

theorem bounded_intensity_tendsto (R : ℕ) (T : Span)
    (A : ℕ → K → Set (Point d)) (B : K → Set (Point d)) (ha : ∀ i k, MeasurableSet (A i k))
    (hb : ∀ k, MeasurableSet (B k)) (he : ∀ p, ∀ᶠ i in atTop, ∀ k, p ∈ A i k ↔ p ∈ B k)
    (c : K → ℕ) :
    Tendsto (fun i => ∏ k, ENNReal.ofReal (poissonWeight
      (intensity d (cellBox d R T ∩ A i k)).toReal (c k))) atTop
      (𝓝 (∏ k, ENNReal.ofReal (poissonWeight (intensity d (cellBox d R T ∩ B k)).toReal
        (c k)))) := by
  refine poisson_tendsto (fun i k => intensity d (cellBox d R T ∩ A i k)) _
    (fun k => measure_eventually _ _ _ (cellBox d R T)
      (fun i => (cellBox_measurable _ _ _).inter (ha i k))
      ((cellBox_measurable _ _ _).inter (hb k)) (cellBox_measurable _ _ _)
      (cellBox_finite _ _ _) (fun _ => Set.inter_subset_left) ?_)
    (fun _ => ne_top_of_le_ne_top (cellBox_finite _ _ _) (measure_mono Set.inter_subset_left)) _
  exact Eventually.of_forall fun p => (he p).mono fun _ h => and_congr Iff.rfl (h k)

end Schedule
end ClockGrid
end
end IsingStability.Stopped
