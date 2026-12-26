import Block32Main

/-! Exact open thresholds for the one-dimensional specialization of the new sufficient test. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section

def oldArg : ℝ := (1296 * Real.log 5)⁻¹
def newArg : ℝ := (81 * coverOptTime 1)⁻¹
def lineTest (k : ℕ) (J h β ν : ℝ) : Prop :=
  load 3 (max 3 k) (coverOptTime 1) (coverBudget 1 J h β 0 ν) < 1/2

theorem time_six : coverOptTime 1 = 2 * Real.log (coverRoot 6) := by
  rw [coverOptTime_line,coverRoot_six]

theorem new_arg_explicit :
    newArg = (162 * Real.log ((5+2*Real.sqrt 7)/3))⁻¹ := by
  rw [newArg,coverOptTime_line,← mul_assoc]
  norm_num

theorem new_arg_mem : newArg ∈ Set.Ioo (0:ℝ) 1 := by
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have hh := Real.log_lt_log (by norm_num : (0:ℝ) < 2) (coverRoot_bounds 6 (by norm_num)).1
  have hp : 1 < 81 * coverOptTime 1 := by rw [time_six];linarith
  exact ⟨inv_pos.mpr (zero_lt_one.trans hp),inv_lt_one_of_one_lt₀ hp⟩

theorem new_arg_gt_old : oldArg < newArg := by
  have a := coverOptTime_pos 1
  have b := Real.log_pos (by norm_num : (1:ℝ) < 5)
  have c := coverOptTime_lt 1
  unfold coverFastTime at c
  have d := Real.log_lt_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) < 5)
  unfold oldArg newArg
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)

theorem load_line (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    load 3 (max 3 k) (coverOptTime 1) (coverBudget 1 J h β 0 ν) =
    81/2 * coverOptTime 1 * Real.tanh (β*(2*J+|h|)) := by
  rw [load,max_eq_left hk,coverBudget]
  norm_num
  ring

theorem line_tanh (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    lineTest k J h β ν ↔ Real.tanh (β*(2*J+|h|)) < newArg := by
  have ht := coverOptTime_pos 1
  rw [lineTest,load_line k hk,newArg,← one_div,lt_div_iff₀ (show 0 < 81 * coverOptTime 1 by positivity)]
  constructor <;> intro hlt <;> linarith

theorem line_iff (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) :
    lineTest k J h β ν ↔ β*(2*J+|h|) < Real.artanh newArg := by
  rw [line_tanh k hk,cover_tanh_lt _ _ new_arg_mem]

theorem line_interval (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) (hj : 0 < J) (hb : 0 ≤ β) :
    lineTest k J h β ν ↔ β ∈ Set.Ico 0 (Real.artanh newArg/(2*J+|h|)) := by
  rw [line_iff k hk,Set.mem_Ico,lt_div_iff₀ (by positivity),and_iff_right hb]

theorem line_boundary (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (he : β*(2*J+|h|) = Real.artanh newArg) :
    load 3 (max 3 k) (coverOptTime 1) (coverBudget 1 J h β 0 ν) = 1/2 ∧
    ¬lineTest k J h β ν := by
  have ht := coverOptTime_pos 1
  constructor
  · rw [load_line k hk,he,Real.tanh_artanh ⟨lt_trans (by norm_num) new_arg_mem.1,new_arg_mem.2⟩,newArg]
    field_simp
  · exact mt (line_iff k hk J h β ν).mp (not_lt.mpr he.ge)

theorem line_mix (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ) (hj : 0 < J)
    (hb : 0 ≤ β) (hn : 0 ≤ ν) (hx : β*(2*J+|h|) < Real.artanh ((81*coverOptTime 1)⁻¹)) :
    CoverMixing 1 k J h β 0 ν :=
  sharp 1 k J h β 0 ν hj hb le_rfl hn ((line_iff k hk J h β ν).mpr hx)

theorem strict_witness (k : ℕ) (hk : k ≤ 3) (J h ν : ℝ) (hj : 0 < J) (hn : 0 ≤ ν) :
    ∃ β : ℝ, 0 < β ∧ ¬coverCriterion 1 k J h β 0 ν ∧ lineTest k J h β ν ∧
      CoverMixing 1 k J h β 0 ν := by
  have ho : oldArg ∈ Set.Ioo (0:ℝ) 1 := cover_line_argument
  have hp : 0 < 2*J+|h| := by positivity
  let b := Real.artanh oldArg / (2*J+|h|)
  have hb : 0 < b := div_pos (Real.artanh_pos ho) hp
  have hx : b*(2*J+|h|) = Real.artanh oldArg := div_mul_cancel₀ _ hp.ne'
  have hs := hx.trans_lt (Real.artanh_lt_artanh (lt_trans (by norm_num) ho.1)
    new_arg_mem.2 new_arg_gt_old)
  exact ⟨b,hb,coverLine_excluded k hk J h b ν hx.ge,(line_iff k hk J h b ν).mpr hs,
    line_mix k hk J h b ν hj hb.le hn hs⟩

theorem arg_ratio : newArg / oldArg = 16*Real.log 5/coverOptTime 1 := by
  have ht := coverOptTime_pos 1
  unfold newArg oldArg
  rw [div_inv_eq_mul]
  field_simp
  ring

theorem beta_ratio (J h : ℝ) (hj : 0 < J) :
    (Real.artanh newArg/(2*J+|h|)) / (Real.artanh oldArg/(2*J+|h|)) =
      Real.artanh newArg / Real.artanh oldArg := by
  exact div_div_div_cancel_right₀ (by positivity : 2*J+|h| ≠ 0) _ _

end
end IsingStability.Stopped.Cover
