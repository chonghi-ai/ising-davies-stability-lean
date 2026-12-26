import ArrivalSame

/-! # The observation sigma algebra and equality for all internal schedules -/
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

structure Observation (d : ℕ) (J h β : ℝ) where
  plan : Schedule d J h β
  data : Space d

namespace Observation
def rect (r : I → ℕ) (x : I → Span) (f : Readings d J h β r → Prop) (D : Set (Tape d)) :
    Set (Observation d J h β) :=
  {p | f (readings p.plan.cube r x p.data.1) ∧ p.data.2 ∈ D}

def generators (d : ℕ) (J h β : ℝ) : Set (Set (Observation d J h β)) :=
  {A | ∃ (K : Type) (_ : Fintype K) (r : K → ℕ) (x : K → Span)
    (f : Readings d J h β r → Prop) (D : Set (Tape d)), MeasurableSet D ∧ A = rect r x f D}

instance : MeasurableSpace (Observation d J h β) := MeasurableSpace.generateFrom (generators d J h β)

theorem pi_system : IsPiSystem (generators d J h β) := by
  rintro A ⟨K,hK,r,x,f,D,hD,rfl⟩ B ⟨L,hL,s,y,g,E,hE,rfl⟩ _
  refine ⟨K ⊕ L,inferInstance,Sum.elim r s,Sum.elim x y,
    fun z => f (fun i => z (.inl i)) ∧ g (fun i => z (.inr i)),D ∩ E,hD.inter hE,?_⟩
  ext p
  exact and_and_and_comm

theorem one_read (R : ℕ) (x : Span) (f : Shot d J h β R → Prop) :
    MeasurableSet {p : Observation d J h β | f (p.plan.cube R p.data.1 x)} := by
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨Unit,inferInstance,fun _ => R,fun _ => x,fun z => f (z ()),Set.univ,.univ,?_⟩
  ext p
  exact ⟨fun h => ⟨h,Set.mem_univ _⟩,fun h => h.1⟩

theorem tape : Measurable (fun p : Observation d J h β => p.data.2) := by
  intro D hD
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => origin,fun _ => True,D,hD,?_⟩
  ext p
  exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩

def pack (S : Schedule d J h β) (ω : Space d) : Observation d J h β := ⟨S,ω⟩

theorem pack_measurable (S : Schedule d J h β) (hd : 0 < d) : Measurable (pack S) := by
  apply measurable_generateFrom
  rintro A ⟨K,hK,r,x,f,D,hD,rfl⟩
  have hm : MeasurableSet {t : Seed | f (readings S.cube r x t)} := by
    let E (z : Readings d J h β r) := {t | readings S.cube r x t = z}
    have hz (z) : MeasurableSet (E z) := by
      simp only [E,readings,funext_iff,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => (measurable_const (a := x i) |>.prodMk measurable_id)
        (S.cube_joint_atom hd (r i) (z i))
    have he : {t | f (readings S.cube r x t)} = ⋃ z : {z // f z}, E z.val := by
      ext t
      exact ⟨fun h => Set.mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun h => by
        obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h
        change f (readings S.cube r x t)
        exact (show readings S.cube r x t = z.val from hz).symm ▸ z.property⟩
    rw [he]
    exact MeasurableSet.iUnion fun z => hz z.val
  exact hm.prod hD

theorem pack_eq (S T : Schedule d J h β) (hd : 0 < d) (hJ : 0 ≤ J) (hb : 0 ≤ β) :
    (common d).map (pack S) = (common d).map (pack T) := by
  have hs := pack_measurable S hd
  have ht := pack_measurable T hd
  refine ext_of_generate_finite (generators d J h β) rfl pi_system ?_ ?_
  · rintro A hA
    have hm : MeasurableSet A := MeasurableSpace.measurableSet_generateFrom hA
    rw [Measure.map_apply hs hm,Measure.map_apply ht hm]
    obtain ⟨K,hK,r,x,f,D,hD,rfl⟩ := hA
    change common d ({t | f (readings S.cube r x t)} ×ˢ D) =
      common d ({t | f (readings T.cube r x t)} ×ˢ D)
    rw [common_rectangle,common_rectangle]
    exact congrArg (· * noise d D) (T.transfer hd hJ hb (S.heat_law hd hJ hb) (S.slices hd hJ hb) r x f)
  rw [Measure.map_apply hs .univ,Measure.map_apply ht .univ]
  rfl
end Observation

end ClockGrid
end
end IsingStability.Stopped


