import ArrivalSegment
import MarkCountDisjoint
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # A measurable random counting measure built out of the keys -/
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

abbrev Point (d : ℕ) := Span × (Fin d → ℤ) × Mark

def pointAt (k : RingKey d) (ω : Space d) : Point d :=
  (S.arrival k ω.1,k.1,S.markAt k ω)

def points (ω : Space d) : Measure (Point d) :=
  Measure.sum fun k => Measure.dirac (S.pointAt k ω)

theorem pointAt_measurable (hd : 0 < d) (k : RingKey d) : Measurable (S.pointAt k) :=
  ((S.arrival_measurable hd k).comp measurable_fst).prodMk
    (measurable_const.prodMk (S.markAt_measurable hd k))

theorem points_measurable (hd : 0 < d) : Measurable S.points := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [points,Measure.sum_apply _ hE]
  exact Measurable.tsum fun k => (Measure.measurable_coe hE).comp
    (Measure.measurable_dirac.comp (S.pointAt_measurable hd k))

def cylinder (a b : Span) (E : ClockCube d R → Set Mark) : Set (Point d) :=
  {p | p.1 ∈ Set.Ioc a b ∧ ∃ x, p.2.1 = latticeSite x ∧ p.2.2 ∈ E x}

theorem cylinder_measurable (a b : Span) (E : ClockCube d R → Set Mark)
    (hE : ∀ x, MeasurableSet (E x)) : MeasurableSet (cylinder a b E) := by
  unfold cylinder
  simp only [Set.ofPred_and,Set.ofPred_exists]
  exact (measurable_fst measurableSet_Ioc).inter (MeasurableSet.iUnion fun x =>
    (measurable_snd.fst (measurableSet_singleton (latticeSite x))).inter
      (measurable_snd.snd (hE x)))

variable {ω : Space d} {a b : Span}

theorem point_count (ht : S.Recurrent ω.1) (hab : a ≤ b) (E : ClockCube d R → Set Mark) :
    S.points ω (cylinder a b E) = (markedCount E (S.timedWord ω R a b) : ℝ≥0∞) := by
  classical
  let w := S.rings R a b ω.1
  let f := shiftedKey (S.offset R ω.1 a) w.2.1
  let g (k : RingKey d) : ℝ≥0∞ := Measure.dirac (S.pointAt k ω) (cylinder a b E)
  have hs : Function.support g ⊆ Set.range f := by
    intro k hk
    have hi : S.pointAt k ω ∈ cylinder a b E := by
      by_contra hn
      apply hk
      simp only [g,Measure.dirac_apply,Set.indicator_of_notMem hn]
    obtain ⟨h₁,x,hx,_⟩ := hi
    have hp := S.timedWord_contains ht hab hx h₁
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
    exact ⟨i,congrArg (fun p => p.2.1) hi⟩
  have he : S.points ω (cylinder a b E) = ∑ i, g (f i) := by
    rw [points,Measure.sum_apply_of_countable]
    have hsum := (shiftedKey_injective _ _).tsum_eq hs
    rw [tsum_fintype] at hsum
    exact hsum.symm
  rw [he]
  let F := sampler _ (clockBins_bounds d J h β) ω.2
  let z (i : Fin w.1) := (w.2.1 i,f i,w.2.2 i,F (f i) (w.2.2 i))
  have hz : S.timedWord ω R a b = List.ofFn z := rfl
  rw [hz,markedCount,List.map_ofFn,List.sum_ofFn,Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : z i ∈ S.timedWord ω R a b := by rw [hz]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨hx,hb,_,hm⟩ := S.timedWord_entry ht hab hi
  have hm' : (z i).2.2.2 = (S.pointAt (f i) ω).2.2 := hm
  have eq : S.pointAt (f i) ω ∈ cylinder a b E ↔ (z i).2.2.2 ∈ E (z i).1 := by
    constructor
    · rintro ⟨_,x,hx',hp⟩
      have he : (z i).1 = x := latticeSite_injective (hx.symm.trans hx')
      rw [he,hm']
      exact hp
    · intro hp
      exact ⟨hb,(z i).1,hx,hm' ▸ hp⟩
  simp only [g,Measure.dirac_apply,Set.indicator]
  by_cases h : S.pointAt (f i) ω ∈ cylinder a b E
  · simp only [ite_eq_left h,Function.comp_apply,ite_eq_left (eq.mp h),Nat.cast_one,Pi.one_apply]
  · simp only [ite_eq_right h,Function.comp_apply,ite_eq_right (mt eq.mpr h),Nat.cast_zero]

end Schedule

end ClockGrid
end
end IsingStability.Stopped




