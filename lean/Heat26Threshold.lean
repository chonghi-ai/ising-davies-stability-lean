import Heat26Order

/-! # Threshold endpoint conventions hold simultaneously at every actual lattice mark -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ClockGrid
open ClockPast
variable {d R U V : ℕ} {J h β : ℝ} {Ω : Type}

open UniformMark
namespace Schedule
variable {S : Schedule d J h β} {ω : Space d} {a b : Span} {X : Span → Bool → Spin (Fin d → ℤ)}

/-- A fixed null mark test sees no points, simultaneously in all space and time. -/
theorem avoids_mark_null (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β)
    (A : Set Mark) (hm : MeasurableSet A) (hz : unitLaw A = 0) :
    ∀ᵐ ω ∂common d, ∀ p : Point d, S.points ω {p} ≠ 0 → p.2.2 ∉ A := by
  have hf (R m : ℕ) :
      ∀ᵐ ω ∂common d, S.points ω (cylinder origin (horizon m) (fun _ : ClockCube d R => A)) = 0 := by
    let E (_ : Unit) (_ : ClockCube d R) := A
    have he : Pairwise (Function.onFun Disjoint
        (fun i => cylinder origin (horizon m) (E i))) :=
      fun _ _ h => (h (Subsingleton.elim _ _)).elim
    have h₁ := S.point_atoms hd (fun _ => origin) (fun _ => horizon m)
      (fun _ => (horizon m).property) E he (fun _ _ => hm) (fun _ => 0)
    rw [ae_iff]
    have hn := (Measure.measurable_coe (cylinder_measurable origin (horizon m)
      (E ()) (fun _ => hm))).comp (S.points_measurable hd)
    have hv := mem_ae_iff_prob_eq_one (μ:=common d) (hn (measurableSet_singleton 0))
    apply ae_iff.mp
    apply hv.mpr
    simpa [E,markArea,hz,poissonWeight,Set.preimage,Function.comp_def] using h₁
  filter_upwards [ae_all_iff.mpr fun R => ae_all_iff.mpr (hf R),S.good_ae hd hJ hb] with ω hw hg
  intro p hp ha
  obtain ⟨k,rfl⟩ := (S.point_positive ω p).mp hp
  obtain ⟨m,hm'⟩ := exists_nat_gt (S.arrival k ω.1).val
  apply hp
  refine measure_mono_null (Set.singleton_subset_iff.mpr ?_) (hw (innerRadius k.1) m)
  exact ⟨⟨S.arrival_pos hg.1 hg.2.1 k,hm'.le⟩,innerSite k.1,(innerSite_lattice _).symm,ha⟩

def OffThresholds (J h β : ℝ) (M : Measure (Point d)) :=
  ∀ p : Point d, M {p} ≠ 0 → p.2.2.val ∉ clockBins d J h β

theorem off_thresholds_ae (S : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    ∀ᵐ ω ∂common d, OffThresholds J h β (S.points ω) := by
  let C := clockBins d J h β
  refine S.avoids_mark_null hd hJ hb ((Subtype.val : Mark → ℝ) ⁻¹' ↑C)
    (measurable_subtypeVal C.finite_toSet.measurableSet) ?_
  rw [unitLaw_apply]
  exact measure_mono_null (Set.image_preimage_subset _ _) (C.finite_toSet.measure_zero volume)

theorem OffThresholds.test {M : Measure (Point d)} (ht : OffThresholds J h β M)
    (p : Point d) (hp : M {p} ≠ 0) (σ : Spin (Fin d → ℤ)) :
    p.2.2.val ≤ latticeProb J h β p.2.1 σ ↔ p.2.2.val < latticeProb J h β p.2.1 σ :=
  ⟨fun hle => lt_of_le_of_ne hle (fun he => ht p hp (by
    rw [he]
    exact clockBins_mem J h β (innerSite p.2.1) (σ ∘ latticeSite))),fun hlt => hlt.le⟩

end Schedule
end ClockGrid
end
end IsingStability.Stopped
