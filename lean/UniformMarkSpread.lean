import UniformMarkRead

/-! # Restoring raw marks inside a finite partition, including empty cells -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


variable {n : ℕ}
variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)

def spread (w : (Fin n → ↥s) → ℝ) : Measure (Fin n → Mark) :=
  ∑ m, ENNReal.ofReal (w m / cellProduct s m) • (law n).restrict (fibre s h1 m)

variable (w : (Fin n → ↥s) → ℝ)

theorem spread_apply (E : Set (Fin n → Mark)) :
    spread s h1 w E = ∑ m, ENNReal.ofReal (w m / cellProduct s m) * law n (E ∩ fibre s h1 m) := by
  rw [spread,sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_apply,smul_eq_mul,fibre,Measure.restrict_apply' (bins_measurable s h1 m)]

theorem spread_fibre (m : Fin n → ↥s) :
    spread s h1 w (fibre s h1 m) =
      ENNReal.ofReal (w m / cellProduct s m) * law n (fibre s h1 m) := by
  rw [spread_apply,Finset.sum_eq_single m,Set.inter_self]
  · intro m' _ hne
    have hh : fibre s h1 m ∩ fibre s h1 m' = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hne (Eq.trans (Eq.symm h.2) h.1)
    rw [hh,measure_empty,mul_zero]
  · exact fun h => (h (Finset.mem_univ m)).elim

include hs in
theorem spread_read (m : Fin n → ↥s) (hw : 0 ≤ w m) (hz : cellProduct s m = 0 → w m = 0) :
    (spread s h1 w (fibre s h1 m)).toReal = w m := by
  rw [spread_fibre,fibre,law_bins s h1 hs,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hw (product_nonneg s hs m)),
    ENNReal.toReal_ofReal (product_nonneg s hs m)]
  by_cases h : cellProduct s m = 0
  · rw [h,hz h,mul_zero]
  exact div_mul_cancel₀ _ h

theorem spread_ae {P : (Fin n → Mark) → Prop}
    (hp : ∀ v, 0 < w (bins s h1 v) → P v) (hw : ∀ m, 0 ≤ w m) :
    ∀ᵐ v ∂spread s h1 w, P v := by
  rw [ae_iff,spread_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases (hw m).eq_or_lt with h|h
  · rw [← h,zero_div,ENNReal.ofReal_zero,zero_mul]
  have he : {v | ¬ P v} ∩ fibre s h1 m = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv => hv.1 (hp v ?_)
    rw [show bins s h1 v = m from hv.2]
    exact h
  rw [he,measure_empty,mul_zero]

end UniformMark
end
end IsingStability.Stopped
