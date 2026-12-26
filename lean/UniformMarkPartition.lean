import UniformMarkBins

/-! # Measured fibres of the whole binned transcript -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


variable {n : ℕ}
variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)

def fibre (m : Fin n → ↥s) : Set (Fin n → Mark) := {v | bins s h1 v = m}

theorem split (μ : Measure (Fin n → Mark)) (E : Set (Fin n → Mark)) (he : MeasurableSet E) :
    μ E = ∑ m, μ (E ∩ fibre s h1 m) := by
  let f := fun m : Fin n → ↥s => E ∩ fibre s h1 m
  have dis : Pairwise (Function.onFun Disjoint f) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi.2) hj.2)
  have allf : ⋃ m, f m = E := by ext v; simp [f,fibre]
  have hm (m : Fin n → ↥s) : MeasurableSet (f m) := he.inter (bins_measurable s h1 m)
  exact (congrArg μ allf.symm).trans ((measure_iUnion dis hm).trans (tsum_fintype _))

theorem split_all (μ : Measure (Fin n → Mark)) :
    μ Set.univ = ∑ m, μ (fibre s h1 m) := by
  simpa only [Set.univ_inter] using split s h1 μ _ MeasurableSet.univ

theorem split_real (μ : Measure (Fin n → Mark)) (hμ : μ Set.univ ≠ ∞) :
    (μ Set.univ).toReal = ∑ m, (μ (fibre s h1 m)).toReal := by
  rw [split_all s h1 μ,ENNReal.toReal_sum]
  exact fun _ _ => ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr hμ))

theorem positive_witness (μ : Measure (Fin n → Mark)) {P : (Fin n → Mark) → Prop}
    (hp : ∀ᵐ v ∂μ, P v) (m : Fin n → ↥s) (h : 0 < (μ (fibre s h1 m)).toReal) :
    ∃ v, bins s h1 v = m ∧ P v := by
  by_contra! hh
  have he : μ (fibre s h1 m) = 0 :=
    measure_mono_null (show fibre s h1 m ⊆ {v | ¬ P v} from fun v hv => hh v hv) (ae_iff.mp hp)
  simp [he] at h

include hs in
theorem split_zero (E : Set (Fin n → Mark)) (m : Fin n → ↥s) (h : cellProduct s m = 0) :
    law n (E ∩ fibre s h1 m) = 0 := by
  apply measure_mono_null Set.inter_subset_right
  rw [fibre,law_bins s h1 hs,h,ENNReal.ofReal_zero]

end UniformMark
end
end IsingStability.Stopped
