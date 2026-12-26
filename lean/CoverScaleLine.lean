import CoverScale

/-! # The exact one-dimensional numerical threshold and its open endpoint -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


theorem cover_line_argument : (1296 * Real.log 5)⁻¹ ∈ Set.Ioo (0:ℝ) 1 := by
  have hl : (4:ℝ)/5 ≤ Real.log 5 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5) using 1
    norm_num
  have h : 1 < 1296 * Real.log 5 := by linarith
  exact ⟨inv_pos.mpr (zero_lt_one.trans h),inv_lt_one_of_one_lt₀ h⟩

theorem cover_tanh_lt (x y : ℝ) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    Real.tanh x < y ↔ x < Real.artanh y := by
  have hx : Real.tanh x ∈ Set.Ioo (-1:ℝ) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  rw [← Real.artanh_lt_artanh_iff hx ⟨lt_trans (by norm_num) hy.1, hy.2⟩, Real.artanh_tanh]

theorem coverLine_value (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    coverFactor 1 k * coverBudget 1 J h β 0 ν =
      648*Real.log 5 * Real.tanh (β*(2*J+|h|)) := by
  rw [coverFactor,coverBudget,max_eq_left (show k ≤ 2*1+1 from hk)]
  norm_num
  ring

theorem coverCriterion_line (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    coverCriterion 1 k J h β 0 ν ↔ β*(2*J+|h|) < Real.artanh ((1296*Real.log 5)⁻¹) := by
  rw [coverCriterion,coverLine_value k hk,← cover_tanh_lt _ _ cover_line_argument]
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [← one_div, lt_div_iff₀ (show 0 < 1296*Real.log 5 by positivity)]
  constructor <;> intro hlt <;> linarith

theorem coverLine_boundary (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (he : β*(2*J+|h|) = Real.artanh ((1296*Real.log 5)⁻¹)) :
    coverFactor 1 k * coverBudget 1 J h β 0 ν = 1/2 := by
  have hw := cover_line_argument
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [coverLine_value k hk,he,Real.tanh_artanh ⟨lt_trans (by norm_num) hw.1,hw.2⟩]
  field_simp
  ring

theorem coverLine_excluded (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (he : Real.artanh ((1296*Real.log 5)⁻¹) ≤ β*(2*J+|h|)) :
    ¬coverCriterion 1 k J h β 0 ν :=
  mt (coverCriterion_line k hk J h β ν).mp (not_lt.mpr he)

theorem coverLine_interval (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) :
    coverCriterion 1 k J h β 0 ν ↔
      β ∈ Set.Ico 0 (Real.artanh ((1296*Real.log 5)⁻¹)/(2*J+|h|)) := by
  rw [coverCriterion_line k hk,Set.mem_Ico,lt_div_iff₀ (by positivity), and_iff_right hb]

end
end IsingStability.Stopped
