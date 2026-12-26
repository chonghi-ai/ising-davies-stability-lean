import Line33
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational certificates for the two distinct gain factors. -/
set_option autoImplicit false
namespace IsingStability.Stopped.Cover
noncomputable section
open Real

theorem log_five : (1.60943791:ℝ) < log 5 ∧ log 5 < 1.60943792 := by
  have a := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num) 4
  have b := log_div_le_sum_range_add (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num) 4
  have e : log ((1+(1:ℝ)/9)/(1-1/9)) = log 5 - (log 2 + log 2) := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [e] at a b
  norm_num [Finset.sum_range_succ] at a b
  constructor <;> linarith only [a,b,log_two_gt_d9,log_two_lt_d9]

theorem root_interval : (3.43050087:ℝ) < coverRoot 6 ∧ coverRoot 6 < 3.430500875 := by
  rw [coverRoot_six]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have hn := Real.sqrt_nonneg (7:ℝ)
  constructor <;> nlinarith

theorem log_six : (1.23270627:ℝ) < log (coverRoot 6) ∧ log (coverRoot 6) < 1.23270629 := by
  have a := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 0.076643436) (by norm_num) 4
  have b := log_div_le_sum_range_add (by norm_num : (0:ℝ) ≤ 0.076643439) (by norm_num) 4
  have hp : 0 < coverRoot 6 := lt_trans (by norm_num) root_interval.1
  have h₁ : (1+(0.076643436:ℝ))/(1-0.076643436) < 4/coverRoot 6 := by
    rw [lt_div_iff₀ hp]
    linarith only [root_interval.2]
  have h₂ : 4/coverRoot 6 < (1+(0.076643439:ℝ))/(1-0.076643439) := by
    rw [div_lt_iff₀ hp]
    linarith only [root_interval.1]
  have h₃ := log_lt_log (by norm_num) h₁
  have h₄ := log_lt_log (by positivity) h₂
  have e : log (4/coverRoot 6) = log 2 + log 2 - log (coverRoot 6) := by
    rw [log_div (by norm_num) hp.ne',← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [e] at h₃ h₄
  norm_num [Finset.sum_range_succ] at a b
  norm_num at h₃ h₄
  constructor <;> linarith only [a,b,h₃,h₄,log_two_gt_d9,log_two_lt_d9]

theorem old_interval : (0.000479425101:ℝ) < oldArg ∧ oldArg < 0.000479425105 := by
  have hl := log_pos (by norm_num : (1:ℝ) < 5)
  unfold oldArg
  rw [← one_div,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [log_five.1,log_five.2]

theorem new_interval : (0.00500755091:ℝ) < newArg ∧ newArg < 0.005007551 := by
  have hl : 0 < log (coverRoot 6) := lt_trans (by norm_num) log_six.1
  rw [newArg,time_six,← one_div,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [log_six.1,log_six.2]

theorem old_artanh : (0.00047942513:ℝ) < artanh oldArg ∧ artanh oldArg < 0.00047942515 := by
  have a := sum_range_le_artanh (by norm_num : (0:ℝ) ≤ 0.000479425101) (by norm_num) 2
  have b := artanh_le_sum_range_add (by norm_num : (0:ℝ) ≤ 0.000479425105) (by norm_num) 2
  refine ⟨lt_trans ?_ (artanh_lt_artanh (by norm_num) (by linarith [old_interval.2]) old_interval.1),
    lt_trans (artanh_lt_artanh (by linarith [old_interval.1]) (by norm_num) old_interval.2) ?_⟩
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ]) a
  · exact lt_of_le_of_lt b (by norm_num [Finset.sum_range_succ])

theorem new_artanh : (0.00500759275:ℝ) < artanh newArg ∧ artanh newArg < 0.00500759288 := by
  have a := sum_range_le_artanh (by norm_num : (0:ℝ) ≤ 0.00500755091) (by norm_num) 2
  have b := artanh_le_sum_range_add (by norm_num : (0:ℝ) ≤ 0.005007551) (by norm_num) 2
  refine ⟨lt_trans ?_ (artanh_lt_artanh (by norm_num) (by linarith [new_interval.2]) new_interval.1),
    lt_trans (artanh_lt_artanh (by linarith [new_interval.1]) (by norm_num) new_interval.2) ?_⟩
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ]) a
  · exact lt_of_le_of_lt b (by norm_num [Finset.sum_range_succ])

theorem tanh_gain :
    (10.444907:ℝ) < newArg / oldArg ∧ newArg / oldArg < 10.444908 := by
  have hp : 0 < oldArg := cover_line_argument.1
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [new_interval.1,new_interval.2,old_interval.1,old_interval.2]

theorem beta_gain (J h : ℝ) (hj : 0 < J) :
    let r := (artanh newArg/(2*J+|h|))/(artanh oldArg/(2*J+|h|))
    (10.444993:ℝ) < r ∧ r < 10.444995 := by
  have hp : 0 < artanh oldArg := lt_trans (by norm_num) old_artanh.1
  dsimp only
  rw [beta_ratio J h hj,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [new_artanh.1,new_artanh.2,old_artanh.1,old_artanh.2]

end
end IsingStability.Stopped.Cover
