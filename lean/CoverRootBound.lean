import CoverRootLine

/-! # Boundary equality and the best time uniform in the dimension -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section


theorem coverOptTime_eq (d : ℕ) :
    let x := Real.exp (-coverOptTime d/2)
    2*x-(2*x-x^2)/(↑(2*(2*d+1)):ℝ) = 1/2 := by
  let m := (↑(2*(2*d+1)):ℝ)
  have hm : 0 < m := by unfold m; positivity
  have hy : 0 < coverRoot m := (show (0:ℝ) < 2 by norm_num).trans (coverRoot_dim d).1
  have hx : Real.exp (-coverOptTime d/2) = (coverRoot m)⁻¹ := by
    rw [show -coverOptTime d/2 = -Real.log (coverRoot m) by unfold coverOptTime m; ring,
      Real.exp_neg, Real.exp_log hy]
  obtain ⟨b,_,he⟩ := coverRoot_split m hm _ hy
  rw [sub_self, mul_zero] at he
  dsimp only
  rw [hx]
  change 2*(coverRoot m)⁻¹ - (2*(coverRoot m)⁻¹-((coverRoot m)⁻¹)^2)/m = 1/2
  field_simp at he ⊢
  linarith only [he]

theorem coverOptCriterion_of_fast (d k : ℕ) (J h β ε ν : ℝ)
    (hf : coverFastCriterion d k J h β ε ν) : coverOptCriterion d k J h β ε ν := by
  have hp := coverOptTime_pos d
  have hm : 0 < max (2*d+1) k := lt_max_of_lt_left (by omega)
  have hl : 4 * coverOptTime d * (↑(2*d+1):ℝ)^2 * ↑(max (2*d+1) k) < coverFastFactor d k := by
    rw [coverFastFactor_eq]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (coverOptTime_lt d) (by norm_num)) (by positivity)) (by positivity)
  rw [coverFastCriterion,cover_budget_iff _ _ (coverFastFactor_pos d k)] at hf
  rw [coverOptCriterion,cover_budget_iff _ _ (by positivity)]
  exact hf.trans ((inv_lt_inv₀ (mul_pos (by norm_num) (coverFastFactor_pos d k))
    (by positivity)).mpr (mul_lt_mul_of_pos_left hl (by norm_num)))

theorem coverOptTime_uniform (t : ℝ) :
    (∀ d : ℕ, 1 ≤ d → coverOptTime d ≤ t) ↔ coverFastTime ≤ t := by
  refine ⟨fun h => ?_,fun h d _ => (coverOptTime_lt d).le.trans h⟩
  rw [← coverFastTime_iff]
  let x := Real.exp (-t/2)
  by_contra! hx
  have hu : 0 < 2*x - 1/2 := sub_pos.mpr hx
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*x-x^2)/(2*x-1/2))
  have hd := (coverOptTime_iff (n+1) t).mpr (h (n+1) (by omega))
  dsimp only at hd
  have he : (2*x-x^2)/(2*x-1/2) < (↑(2*(2*(n+1)+1)):ℝ) :=
    hn.trans_le (by exact_mod_cast (show n ≤ 2*(2*(n+1)+1) by omega))
  have hh := (div_lt_iff₀ hu).mp he
  have hg : (2*x-x^2)/(↑(2*(2*(n+1)+1)):ℝ) < 2*x-1/2 :=
    (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm (2*x-1/2)];exact hh)
  change 2*x-(2*x-x^2)/(↑(2*(2*(n+1)+1)):ℝ) ≤ 1/2 at hd
  linarith only [hg,hd]

end
end IsingStability.Stopped
