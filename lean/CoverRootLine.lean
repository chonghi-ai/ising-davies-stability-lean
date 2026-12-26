import CoverRoot

/-! # The six-sector threshold and strict improvement over the uniform cover time -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


theorem coverRoot_six : coverRoot 6 = (5 + 2 * Real.sqrt 7) / 3 := by
  obtain ⟨b,hb,he⟩ := coverRoot_split 6 (by norm_num) ((5+2*Real.sqrt 7)/3) (by positivity)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have hz : b * ((5+2*Real.sqrt 7)/3-coverRoot 6) = 0 := by
    rw [← he]
    linarith only [hs]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb.ne')).symm

theorem coverOptTime_line : coverOptTime 1 = 2 * Real.log ((5 + 2 * Real.sqrt 7) / 3) := by
  norm_num [coverOptTime,coverRoot_six]

theorem coverOpt_line_argument : (1296 * Real.log (coverRoot 6))⁻¹ ∈ Set.Ioo (0:ℝ) 1 := by
  have hc := (coverRoot_bounds 6 (by norm_num)).1
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have h : 1 < 1296 * Real.log (coverRoot 6) := by
    linarith only [hl,Real.log_lt_log (by norm_num) hc]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h),inv_lt_one_of_one_lt₀ h⟩

theorem coverOptLine_value (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    4*coverOptTime 1*(↑(2*1+1 : ℕ):ℝ)^2*↑(max (2*1+1) k)*coverBudget 1 J h β 0 ν =
      648*Real.log (coverRoot 6) * Real.tanh (β*(2*J+|h|)) := by
  rw [coverOptTime,coverBudget,max_eq_left (show k ≤ 2*1+1 from hk)]
  norm_num
  ring

theorem coverOptCriterion_line (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    coverOptCriterion 1 k J h β 0 ν ↔
      β*(2*J+|h|) < Real.artanh ((1296*Real.log (coverRoot 6))⁻¹) := by
  rw [coverOptCriterion,coverOptLine_value k hk,← cover_tanh_lt _ _ coverOpt_line_argument]
  have hl : 0 < Real.log (coverRoot 6) :=
    Real.log_pos ((show (1:ℝ) < 2 by norm_num).trans (coverRoot_bounds _ (by norm_num)).1)
  rw [← one_div, lt_div_iff₀ (show 0 < 1296*Real.log (coverRoot 6) by positivity)]
  constructor <;> intro hlt <;> linarith

theorem coverOptCriterion_line_explicit (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    coverOptCriterion 1 k J h β 0 ν ↔
      β*(2*J+|h|) < Real.artanh ((1296*Real.log ((5+2*Real.sqrt 7)/3))⁻¹) := by
  rw [coverOptCriterion_line k hk,coverRoot_six]

theorem coverOpt_line_strict :
    Real.artanh ((1296*Real.log 4)⁻¹) < Real.artanh ((1296*Real.log (coverRoot 6))⁻¹) := by
  have hw := coverRoot_bounds 6 (by norm_num)
  have hp := Real.log_pos ((show (1:ℝ) < 2 by norm_num).trans hw.1)
  have hl := Real.log_lt_log (lt_trans (by norm_num) hw.1) hw.2
  exact Real.artanh_lt_artanh (lt_trans (by norm_num) coverFast_line_argument.1)
    coverOpt_line_argument.2 ((inv_lt_inv₀ (mul_pos (by norm_num) (hp.trans hl))
      (mul_pos (by norm_num) hp)).mpr (mul_lt_mul_of_pos_left hl (by norm_num)))

theorem coverOpt_line_witness (k : ℕ) (hk : k ≤ 3) (J h ν : ℝ) (hJ : 0 < J) :
    ∃ β : ℝ, 0 < β ∧ coverOptCriterion 1 k J h β 0 ν ∧ ¬coverFastCriterion 1 k J h β 0 ν := by
  have hp : 0 < 2*J+|h| := by positivity
  refine ⟨Real.artanh ((1296*Real.log 4)⁻¹)/(2*J+|h|),
    div_pos (Real.artanh_pos coverFast_line_argument) hp,?_⟩
  rw [coverOptCriterion_line k hk,coverFastCriterion_line k hk,div_mul_cancel₀ _ hp.ne']
  exact ⟨coverOpt_line_strict,lt_irrefl _⟩

end
end IsingStability.Stopped
