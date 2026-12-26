import Borel26Intensity

/-! # Counts and product intensity on disjoint strips -/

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

variable [Fintype I] {a b : I → Span} {r : I → ℕ}

theorem strips_intensity (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark) (hm : ∀ i k x, MeasurableSet (E i k x))
    (k : K) : (intensity d (strips a b E k)).toReal =
    ∑ i, ((b i).val-(a i).val) * markArea (E i k) := by
  have hdj : Pairwise (Function.onFun Disjoint (fun i => cylinder (a i) (b i) (E i k))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (hs (Finset.mem_univ i) (Finset.mem_univ j) hij) hp.1 hq.1
  have hn (i : I) : 0 ≤ ((b i).val-(a i).val) * markArea (E i k) :=
    mul_nonneg (sub_nonneg.mpr (show (a i).val ≤ (b i).val from hab i)) (markArea_nonneg _)
  rw [strips,measure_iUnion hdj (fun i => cylinder_measurable _ _ _ (hm i k)),tsum_fintype]
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => cylinder_intensity (hab i)
    _ (hm i k))
  rw [he, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hn i)]

variable (S : Schedule d J h β) [Fintype K]

theorem strips_atoms (hd : 0 < d) (hab : ∀ i, a i ≤ b i) (hs : Separated a b Finset.univ)
    (E : ∀ i, K → ClockCube d (r i) → Set Mark)
    (hdj : ∀ i x, Pairwise (Function.onFun Disjoint (fun k => E i k x)))
    (hm : ∀ i k x, MeasurableSet (E i k x)) (c : K → ℕ) :
    common d {ω | ∀ k, S.points ω (strips a b E k) = c k} =
      ∏ k, ENNReal.ofReal (poissonWeight (intensity d (strips a b E k)).toReal (c k)) := by
  simp_rw [strips_intensity hab hs E hm]
  refine Eq.trans ?_ (S.unions_poisson hd hab hs E hdj hm c).2
  apply measure_congr
  filter_upwards [common_ae (S.recurrent_ae hd)] with ω ht
  exact forall_congr' fun i => by
    rw [S.strips_count ht hab hs E hm,Nat.cast_inj]

end Schedule
end ClockGrid
end
end IsingStability.Stopped
