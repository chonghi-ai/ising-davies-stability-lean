import CoverScaleWindow

/-! # A shorter time from the convex-combination estimate -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


def coverFastTime : ℝ := 2 * Real.log 4

def coverFastFactor (d k : ℕ) : ℝ :=
  8 * Real.log 4 * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k)

def coverFastCriterion (d k : ℕ) (J h β ε ν : ℝ) : Prop :=
  coverFastFactor d k * coverBudget d J h β ε ν < 1/2

theorem coverFastTime_pos : 0 < coverFastTime :=
  mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem coverFastTime_decay : 2*Real.exp (-coverFastTime/2) = 1/2 := by
  rw [coverFastTime, show -(2 * Real.log 4)/2 = -Real.log 4 by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem coverFastTime_iff (t : ℝ) : 2*Real.exp (-t/2) ≤ 1/2 ↔ coverFastTime ≤ t := by
  rw [← coverFastTime_decay, mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2),
    Real.exp_le_exp]
  constructor <;> intro h <;> linarith

theorem coverFastFactor_pos (d k : ℕ) : 0 < coverFastFactor d k := by
  have h : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hm : 0 < max (2*d+1) k := lt_max_of_lt_left (by omega)
  unfold coverFastFactor
  positivity

theorem coverFastFactor_eq (d k : ℕ) :
    coverFastFactor d k = 4*coverFastTime*(↑(2*d+1) : ℝ)^2*↑(max (2*d+1) k) := by
  unfold coverFastFactor coverFastTime
  ring

theorem coverFastCriterion_apply (d k : ℕ) (J h β ε ν s : ℝ)
    (hs : s ≤ coverBudget d J h β ε ν) (hc : coverFastCriterion d k J h β ε ν) :
    4*coverFastTime * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k) * s < 1/2 := by
  rw [← coverFastFactor_eq]
  exact (mul_le_mul_of_nonneg_left hs (coverFastFactor_pos d k).le).trans_lt hc

theorem coverFastCriterion_expand (d k : ℕ) (J h β ε ν : ℝ) :
    coverFastCriterion d k J h β ε ν ↔
    8*Real.log 4 * (↑(2*d+1) : ℝ)^2 * ↑(max (2*d+1) k) *
      ((↑(2*d+1) : ℝ) * Real.tanh (β * (2*(d:ℝ)*J + |h|)) + ε*ν) < 1/2 :=
  Iff.rfl

theorem coverFast_line_argument : (1296 * Real.log 4)⁻¹ ∈ Set.Ioo (0:ℝ) 1 := by
  have hl : (3:ℝ)/4 ≤ Real.log 4 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4) using 1
    norm_num
  have h : 1 < 1296 * Real.log 4 := by linarith
  exact ⟨inv_pos.mpr (zero_lt_one.trans h),inv_lt_one_of_one_lt₀ h⟩

theorem coverFastLine_value (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    coverFastFactor 1 k * coverBudget 1 J h β 0 ν =
      648*Real.log 4 * Real.tanh (β*(2*J+|h|)) := by
  rw [coverFastFactor,coverBudget,max_eq_left (show k ≤ 2*1+1 from hk)]
  norm_num
  ring

theorem coverFastCriterion_line (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    coverFastCriterion 1 k J h β 0 ν ↔ β*(2*J+|h|) < Real.artanh ((1296*Real.log 4)⁻¹) := by
  rw [coverFastCriterion,coverFastLine_value k hk,← cover_tanh_lt _ _ coverFast_line_argument]
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [← one_div, lt_div_iff₀ (show 0 < 1296*Real.log 4 by positivity)]
  constructor <;> intro hlt <;> linarith

theorem coverFastLine_boundary (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (he : β*(2*J+|h|) = Real.artanh ((1296*Real.log 4)⁻¹)) :
    coverFastFactor 1 k * coverBudget 1 J h β 0 ν = 1/2 := by
  have hw := coverFast_line_argument
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [coverFastLine_value k hk,he,Real.tanh_artanh ⟨lt_trans (by norm_num) hw.1,hw.2⟩]
  field_simp
  ring

theorem coverFastLine_excluded (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (he : Real.artanh ((1296*Real.log 4)⁻¹) ≤ β*(2*J+|h|)) :
    ¬coverFastCriterion 1 k J h β 0 ν :=
  mt (coverFastCriterion_line k hk J h β ν).mp (not_lt.mpr he)

theorem coverFastLine_interval (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (hJ : 0 < J) (hb : 0 ≤ β) :
    coverFastCriterion 1 k J h β 0 ν ↔
      β ∈ Set.Ico 0 (Real.artanh ((1296*Real.log 4)⁻¹)/(2*J+|h|)) := by
  rw [coverFastCriterion_line k hk,Set.mem_Ico,lt_div_iff₀ (by positivity), and_iff_right hb]

end
end IsingStability.Stopped
