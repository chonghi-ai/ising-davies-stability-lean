import Exhaust26Limit

/-! # Finite-intensity joint atoms by monotone exhaustion -/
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

theorem exhaustion (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (law : ∀ (K : Type) [Fintype K] (R : ℕ) (T : Span) (B : K → Set (Point d)),
      (∀ k, MeasurableSet (B k)) → Pairwise (Function.onFun Disjoint B) →
      (∀ k, B k ⊆ cellBox d R T) → ∀ c : K → ℕ,
      common d {ω | ∀ k, S.points ω (B k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (B k)).toReal (c k))) :
    PoissonInput (common d) S.points := by
  refine ⟨S.points_measurable hd,?_⟩
  intro K _ B hm hj hf c
  let F (A : K → Set (Point d)) := {ω | ∀ k, S.points ω (A k) = c k}
  have hme (A : K → Set (Point d)) (ha : ∀ k, MeasurableSet (A k)) : MeasurableSet (F A) := by
    simp only [F,Set.ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      ((Measure.measurable_coe (ha k)).comp (S.points_measurable hd)) (measurableSet_singleton _)
  let C := fun (n : ℕ) k => trunc (B k) n
  have hm' (n : ℕ) (k : K) := trunc_meas (hm k) n
  have ht := measure_eventually (common d) (fun n => F (C n)) (F B) Set.univ
    (fun n => hme _ (hm' n)) (hme B hm) MeasurableSet.univ (measure_ne_top _ _)
    (fun _ => Set.subset_univ _) (by
      filter_upwards [S.good_ae hd hJ hb] with ω hg
      have he : ∀ᶠ i in atTop, ∀ k, S.points ω (C i k) = c k ↔ S.points ω (B k) = c k :=
        eventually_all.mpr fun k => nat_atom_limit _ _ (trunc_limit (B k) _ (S.points_zero hg))
          (S.trunc_nat hg (B k)) (fun _ => measure_mono Set.inter_subset_left) (c k)
      filter_upwards [he] with i hi
      exact forall_congr' hi)
  have hp := poisson_tendsto (fun i k => intensity d (C i k)) (fun k => intensity d (B k))
    (fun k => trunc_limit _ _ (intensity_zero d)) hf c
  refine tendsto_nhds_unique ht (hp.congr fun n => ?_)
  exact (law K n (horizon n) (C n) (hm' n)
    (fun _ _ h => (hj h).mono Set.inter_subset_left Set.inter_subset_left)
    (fun _ => Set.inter_subset_right) c).symm

end Schedule
end ClockGrid
end
end IsingStability.Stopped
