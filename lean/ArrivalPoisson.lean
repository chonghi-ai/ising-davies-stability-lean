import ArrivalPoint
import MarkCountLaw

/-! # Poisson law of the counting measure on disjoint marked cylinders -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace ClockGrid
open MeasureTheory Filter Topology
open scoped ENNReal

open ClockPast UniformMark
variable {d R U : ℕ} {J h β : ℝ}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {P : Paths Ω d J h β} {Q : Paths Ω' d J h β}
    {I : Type} [Fintype I]

namespace Schedule
variable (S : Schedule d J h β)

theorem finite_sites (R : ℕ) (ω : Space d) (ht : S.Recurrent ω.1)
    (a b : Span) (hab : a ≤ b) :
    {k | S.arrival k ω.1 ∈ Set.Ioc a b ∧ ∃ x : ClockCube d R, k.1 = latticeSite x}.Finite := by
  classical
  refine (Set.finite_range (fun p : ↥(S.timedWord ω R a b).toFinset => p.val.2.1)).subset ?_
  rintro k ⟨hi,x,hx⟩
  exact ⟨⟨_,List.mem_toFinset.mpr (S.timedWord_contains ht hab hx hi)⟩,rfl⟩

theorem local_finite {ω : Space d} (ht : S.Recurrent ω.1) (ho : S.Ordinary ω.1)
    (A : Finset (Fin d → ℤ)) (b : Span) :
    {k | S.arrival k ω.1 ≤ b ∧ k.1 ∈ A}.Finite := by
  let R := A.sup innerRadius
  refine (S.finite_sites R ω ht origin b b.property).subset ?_
  rintro k ⟨hk,hx⟩
  have hr : innerRadius k.1 ≤ R := Finset.le_sup hx
  exact ⟨⟨S.arrival_pos ht ho k,hk⟩,clockInclude d hr (innerSite k.1),
    by rw [latticeSite_include,innerSite_lattice]⟩

theorem point_law (hd : 0 < d) (a b : I → Span) (hab : ∀ i, a i ≤ b i)
    (E : I → ClockCube d R → Set Mark)
    (hdj : Pairwise (Function.onFun Disjoint (fun i => cylinder (a i) (b i) (E i))))
    (hm : ∀ i x, MeasurableSet (E i x)) :
    let X := fun (ω : Space d) i => ⌊(S.points ω (cylinder (a i) (b i) (E i))).toReal⌋₊
    Measurable X ∧ (common d).map X = Measure.pi
      (fun i => markPoisson (((b i).val-(a i).val) * markArea (E i))) := by
  have hs : Pairwise (Function.onFun Disjoint (fun i => markBox (a i) (b i) (E i))) := by
    intro i j h
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x,z,v⟩ ⟨ha,he⟩ ⟨hb,hf⟩
    have hu : (x,latticeSite z,v) ∈ cylinder (a i) (b i) (E i) := ⟨ha,z,rfl,he⟩
    exact Set.disjoint_left.mp (hdj h) hu ⟨hb,z,rfl,hf⟩
  refine ⟨Measurable.of_eval (fun i => ?_),?_⟩
  · have mf : Measurable (Nat.floor : ℝ → ℕ) := (show Monotone (Nat.floor : ℝ → ℕ) from
      fun _ _ h => Nat.floor_mono h).measurable
    exact mf.comp (((Measure.measurable_coe (cylinder_measurable (a i) (b i) _ (hm i))).comp
      (S.points_measurable hd)).ennreal_toReal)
  · refine (S.disjoint_law_ae hd a b hab E hs hm _ ?_).2
    filter_upwards [common_ae (S.recurrent_ae hd)] with ω ht
    intro i
    rw [S.point_count ht (hab i),ENNReal.toReal_natCast,Nat.floor_natCast]
    rfl

theorem point_atoms (hd : 0 < d) (a b : I → Span) (hab : ∀ i, a i ≤ b i)
    (E : I → ClockCube d R → Set Mark)
    (hdj : Pairwise (Function.onFun Disjoint (fun i => cylinder (a i) (b i) (E i))))
    (hm : ∀ i x, MeasurableSet (E i x)) (n : I → ℕ) :
    common d {ω | ∀ i, S.points ω (cylinder (a i) (b i) (E i)) = n i} =
      ∏ i, ENNReal.ofReal (poissonWeight (((b i).val-(a i).val) * markArea (E i)) (n i)) := by
  have hs : Pairwise (Function.onFun Disjoint (fun i => markBox (a i) (b i) (E i))) := by
    intro i j h
    refine Set.disjoint_left.mpr ?_
    rintro ⟨x,z,v⟩ ⟨ha,he⟩ ⟨hb,hf⟩
    have hu : (x,latticeSite z,v) ∈ cylinder (a i) (b i) (E i) := ⟨ha,z,rfl,he⟩
    exact Set.disjoint_left.mp (hdj h) hu ⟨hb,z,rfl,hf⟩
  refine Eq.trans ?_ (S.disjoint_poisson hd a b hab E hs hm n).2
  apply measure_congr
  filter_upwards [common_ae (S.recurrent_ae hd)] with ω ht
  exact forall_congr' fun i => by
    rw [S.point_count ht (hab i),Nat.cast_inj]
    rfl

end Schedule

end ClockGrid
end
end IsingStability.Stopped



