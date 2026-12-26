import CoverScaleFast

/-! # Strict inclusions of the two numerical tests -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


theorem coverFastTime_lt : coverFastTime < coverTime :=
  mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num : (4:ℝ) < 5)) (by norm_num)

theorem coverFastFactor_lt (d k : ℕ) : coverFastFactor d k < coverFactor d k := by
  have hm : 0 < max (2*d+1) k := lt_max_of_lt_left (by omega)
  rw [coverFactor_eq, coverFastFactor_eq]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left coverFastTime_lt (by norm_num)) (by positivity)) (by positivity)

theorem coverFast_cap_lt (d k : ℕ) : (2 * coverFactor d k)⁻¹ < (2 * coverFastFactor d k)⁻¹ :=
  inv_lt_inv₀ (mul_pos (by norm_num) (coverFactor_pos d k))
    (mul_pos (by norm_num) (coverFastFactor_pos d k)) |>.mpr
    (mul_lt_mul_of_pos_left (coverFastFactor_lt d k) (by norm_num))

theorem coverCriterion_improves (d k : ℕ) (J h β ε ν : ℝ) (hc : coverCriterion d k J h β ε ν) :
    coverFastCriterion d k J h β ε ν := by
  rw [coverFastCriterion,cover_budget_iff _ _ (coverFastFactor_pos d k)]
  rw [coverCriterion,cover_budget_iff _ _ (coverFactor_pos d k)] at hc
  exact hc.trans (coverFast_cap_lt d k)

theorem coverFastCriterion_window (d k : ℕ) (J h β ε ν : ℝ)
    (hd : 0 < d) (hJ : 0 < J) (hb : 0 ≤ β) (he : 0 ≤ ε*ν) :
    let C := (2*coverFastFactor d k)⁻¹
    coverFastCriterion d k J h β ε ν ↔ ε*ν < C ∧
      β ∈ Set.Ico 0 (Real.artanh ((C - ε*ν)/(↑(2*d+1) : ℝ)) / (2*(d:ℝ)*J+|h|)) := by
  have hl : (3:ℝ)/4 ≤ Real.log 4 :=
    (show (3:ℝ)/4 ≤ 1 - (4:ℝ)⁻¹ by norm_num).trans (Real.one_sub_inv_le_log_of_pos (by norm_num))
  dsimp only
  rw [coverFastCriterion, cover_budget_iff _ _ (coverFastFactor_pos d k)]
  exact cover_window_iff d _ J h β ε ν (cover_cap_mem d k _ hl).2 hd hJ hb he

theorem coverFast_line_strict :
    Real.artanh ((1296*Real.log 5)⁻¹) < Real.artanh ((1296*Real.log 4)⁻¹) := by
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hl := Real.log_lt_log (by norm_num) (by norm_num : (4:ℝ) < 5)
  exact Real.artanh_lt_artanh (lt_trans (by norm_num) cover_line_argument.1)
    coverFast_line_argument.2 ((inv_lt_inv₀ (mul_pos (by norm_num) (hp.trans hl))
      (mul_pos (by norm_num) hp)).mpr (mul_lt_mul_of_pos_left hl (by norm_num)))

theorem coverFast_line_witness (k : ℕ) (hk : k ≤ 3) (J h ν : ℝ) (hJ : 0 < J) :
    ∃ β : ℝ, 0 < β ∧ coverFastCriterion 1 k J h β 0 ν ∧ ¬coverCriterion 1 k J h β 0 ν := by
  have hp : 0 < 2*J+|h| := by positivity
  refine ⟨Real.artanh ((1296*Real.log 5)⁻¹)/(2*J+|h|),
    div_pos (Real.artanh_pos cover_line_argument) hp,?_⟩
  rw [coverFastCriterion_line k hk,coverCriterion_line k hk,div_mul_cancel₀ _ hp.ne']
  exact ⟨coverFast_line_strict,lt_irrefl _⟩

end
end IsingStability.Stopped
