import ArrivalUnions

/-! # Product intensity on the marked spacetime and its finite boxes -/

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

def intensity (d : ℕ) : Measure (Point d) :=
  (Measure.comap (Subtype.val : Span → ℝ) volume).prod (Measure.count.prod unitLaw)

def cellBox (d R : ℕ) (T : Span) : Set (Point d) :=
  cylinder (d := d) (R := R) origin T (fun _ => Set.univ)

theorem cellBox_measurable (d R : ℕ) (T : Span) : MeasurableSet (cellBox d R T) :=
  cylinder_measurable _ _ _ (fun _ => MeasurableSet.univ)

theorem span_volume (a b : Span) :
    (Measure.comap (Subtype.val : Span → ℝ) volume) (Set.Ioc a b) =
    ENNReal.ofReal (b.val-a.val) := by
  have he : (Subtype.val : Span → ℝ) '' Set.Ioc a b = Set.Ioc a.val b.val := by
    ext x
    constructor
    · rintro ⟨_,hx,rfl⟩
      exact hx
    exact fun hx => ⟨⟨x,a.property.trans hx.1.le⟩,hx,rfl⟩
  have hh : MeasurableEmbedding (Subtype.val : Span → ℝ) := MeasurableEmbedding.subtypeVal measurableSet_Ici
  rw [hh.comap_apply,he,Real.volume_Ioc]

theorem cylinder_intensity {a b : Span} (hab : a ≤ b)
    (E : ClockCube d R → Set Mark) (hm : ∀ x, MeasurableSet (E x)) :
    intensity d (cylinder a b E) = ENNReal.ofReal ((b.val-a.val) * markArea E) := by
  let A := fun x => ({latticeSite x} : Set (Fin d → ℤ)) ×ˢ E x
  have he : cylinder a b E = Set.Ioc a b ×ˢ (⋃ x, A x) := by
    ext p
    simp [A,cylinder]
  have hj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij (latticeSite_injective ?_)
    exact (show x.1 = latticeSite i from hi.1).symm.trans hj.1
  rw [he,intensity,Measure.prod_prod,span_volume,measure_iUnion hj
    (fun i => (measurableSet_singleton _).prod (hm i)),tsum_fintype,
    ENNReal.ofReal_mul (sub_nonneg.mpr (show a.val ≤ b.val from hab)), markArea_value]
  simp [A,Measure.prod_prod]

theorem cellBox_finite (d R : ℕ) (T : Span) : intensity d (cellBox d R T) ≠ ⊤ := by
  rw [cellBox,cylinder_intensity (show origin ≤ T from T.property)
    _ (fun _ => MeasurableSet.univ)]
  exact ENNReal.ofReal_ne_top

end Schedule
end ClockGrid
end
end IsingStability.Stopped
