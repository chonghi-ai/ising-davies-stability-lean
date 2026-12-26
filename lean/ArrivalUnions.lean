import ArrivalHarris

/-! # Point measure law on finite unions, with window sizes varying between slabs -/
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

variable {K : Type} {a b : I → Span} {r : I → ℕ}

def strips (a b : I → Span) (E : ∀ i, K → ClockCube d (r i) → Set Mark)
    (k : K) := ⋃ i, cylinder (a i) (b i) (E i k)

theorem measure_strips (hs : Separated a b Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark) (hm : ∀ i k x, MeasurableSet (E i k x))
    (ω : Space d) (k : K) :
    S.points ω (strips a b E k) = ∑ i, S.points ω (cylinder (a i) (b i) (E i k)) := by
  have hdj : Pairwise (Function.onFun Disjoint (fun i => cylinder (a i) (b i) (E i k))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (hs (Finset.mem_univ i) (Finset.mem_univ j) hij) hp.1 hq.1
  rw [strips,measure_iUnion hdj (fun i => cylinder_measurable _ _ _ (hm i k)),tsum_fintype]

theorem strips_count {ω : Space d} (ht : S.Recurrent ω.1) (hab : ∀ i, a i ≤ b i)
    (hs : Separated a b Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark) (hm : ∀ i k x, MeasurableSet (E i k x))
    (k : K) :
    S.points ω (strips a b E k) = ((∑ i, markedCount (E i k)
      (S.markedRings (r i) (a i) (b i) ω) : ℕ) : ℝ≥0∞) := by
  rw [S.measure_strips hs E hm,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => S.point_count ht (hab i) _

variable [Fintype K]

theorem strips_law (hd : 0 < d) (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark)
    (hdj : ∀ i x, Pairwise (Function.onFun Disjoint (fun k => E i k x)))
    (hm : ∀ i k x, MeasurableSet (E i k x)) :
    let X := fun (ω : Space d) k => ⌊(S.points ω (strips a b E k)).toReal⌋₊
    Measurable X ∧ (common d).map X = Measure.pi
      (fun k => markPoisson (∑ i, ((b i).val-(a i).val) * markArea (E i k))) := by
  let Y (ω : Space d) (k : K) := ∑ i, markedCount (E i k) (S.markedRings (r i) (a i) (b i) ω)
  let ρ (k : K) := ∑ i, ((b i).val-(a i).val) * markArea (E i k)
  have hy := poisson_product ρ (fun k => Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (show (a i).val ≤ (b i).val from hab i)) (markArea_nonneg _))
    Y (S.unions_poisson hd hab hs E hdj hm)
  refine ⟨Measurable.of_eval fun k => ?_,Eq.trans (b := (common d).map Y) ?_ hy.2⟩
  · have mf : Measurable (Nat.floor : ℝ → ℕ) := (show Monotone (Nat.floor : ℝ → ℕ) from
      fun _ _ h => Nat.floor_mono h).measurable
    have hm' : MeasurableSet (strips a b E k) :=
      MeasurableSet.iUnion fun i => cylinder_measurable _ _ _ (hm i k)
    exact mf.comp (((Measure.measurable_coe hm').comp (S.points_measurable hd)).ennreal_toReal)
  · apply Measure.map_congr
    filter_upwards [common_ae (S.recurrent_ae hd)] with ω ht
    funext k
    rw [S.strips_count ht hab hs E hm,ENNReal.toReal_natCast,Nat.floor_natCast]

end Schedule

end ClockGrid
end
end IsingStability.Stopped


