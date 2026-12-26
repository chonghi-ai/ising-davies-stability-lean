import Gain33
import Last33

/-! Gain and endpoint certificates for the refined support bound. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Cover.Last
noncomputable section
open Real

theorem interval : (0.0056334947:ℝ) < arg ∧ arg < 0.005633495 := by
  have e := (div_eq_iff new_arg_mem.1.ne').mp gain
  constructor <;> linarith only [e,new_interval.1,new_interval.2]

theorem tanh_gain :
    (11.75052:ℝ) < arg / oldArg ∧ arg / oldArg < 11.75053 := by
  have hp : 0 < oldArg := cover_line_argument.1
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [interval.1,interval.2,old_interval.1,old_interval.2]

theorem arg_artanh : (0.0056335542:ℝ) < artanh arg ∧ artanh arg < 0.0056335547 := by
  have a := sum_range_le_artanh (by norm_num : (0:ℝ) ≤ 0.0056334947) (by norm_num) 2
  have b := artanh_le_sum_range_add (by norm_num : (0:ℝ) ≤ 0.005633495) (by norm_num) 2
  refine ⟨lt_trans ?_ (artanh_lt_artanh (by norm_num) arg_mem.2 interval.1),
    lt_trans (artanh_lt_artanh (by linarith [interval.1]) (by norm_num) interval.2) ?_⟩
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ]) a
  · exact lt_of_le_of_lt b (by norm_num [Finset.sum_range_succ])

theorem beta_gain (J h : ℝ) (hj : 0 < J) :
    let r := (artanh arg/(2*J+|h|))/(artanh oldArg/(2*J+|h|))
    (11.75064:ℝ) < r ∧ r < 11.75065 := by
  have hp : 0 < artanh oldArg := lt_trans (by norm_num) old_artanh.1
  dsimp only
  rw [div_div_div_cancel_right₀ (by positivity : 2*J+|h| ≠ 0),lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [arg_artanh.1,arg_artanh.2,old_artanh.1,old_artanh.2]

theorem line_boundary (k : ℕ) (hk : k ≤ 3) (J h β ν : ℝ)
    (he : β*(2*J+|h|) = artanh arg) :
    load 3 (max 3 k) (coverOptTime 1) (coverBudget 1 J h β 0 ν) = 1/2 := by
  have ht := coverOptTime_pos 1
  rw [load_line k hk,he,tanh_artanh ⟨lt_trans (by norm_num) arg_mem.1,arg_mem.2⟩,arg]
  field_simp
  norm_num

end
end IsingStability.Stopped.Cover.Last
