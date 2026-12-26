import UniformMarkSpread

/-! # Reconstructing the whole continuous product law -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace UniformMark
open MeasureTheory
open scoped ENNReal


variable (s : Finset ℝ) (h1 : 1 ∈ s) (hs : ∀ x ∈ s, x ∈ Set.Icc (0:ℝ) 1)

variable {Y : Type} [Fintype Y] {n : ℕ}
    (w : Y → (Fin n → ↥s) → ℝ) (hw : ∀ y m, 0 ≤ w y m)
    (c : ℝ) (hc : ∀ m, (∑ y, w y m) = c * cellProduct s m)

include hs hw hc in
theorem spread_sum :
    (∑ y, spread s h1 (w y)) = ENNReal.ofReal c • law n := by
  apply Measure.ext
  intro E he
  rw [sum_apply,smul_apply,smul_eq_mul,split s h1 (law n) E he,Finset.mul_sum]
  simp only [spread_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg
    (fun y _ => div_nonneg (hw y m) (product_nonneg s hs m)),← Finset.sum_div,hc]
  by_cases h : cellProduct s m = 0
  · rw [split_zero s h1 hs E m h,mul_zero,mul_zero]
  rw [mul_div_cancel_right₀ _ h]

include hw hc in
theorem weight_zero (y : Y) (m : Fin n → ↥s) (hz : cellProduct s m = 0) :
    w y m = 0 := by
  refine le_antisymm ((Finset.single_le_sum (fun z _ => hw z m)
    (Finset.mem_univ y)).trans ?_) (hw y m)
  rw [hc,hz,mul_zero]

include hs hw hc in
theorem weighted_read (y : Y) (m : Fin n → ↥s) :
    (spread s h1 (w y) (fibre s h1 m)).toReal = w y m :=
  spread_read s h1 hs (w y) m (hw y m) (weight_zero s w hw c hc y m)

end UniformMark
end
end IsingStability.Stopped
