import BD29Rows

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

def mix (r A B : ℝ) : ℝ := (r*A+B)/(1+r)
def val (r : ℝ) : ℝ := mix r 1 (-1)

variable {u v w p q A B : ℝ}

theorem val_order (hu : 0 < u) (hv : 0 < v) : val u ≤ val v ↔ u ≤ v := by
  unfold val mix
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem mix_mono (hu : 0 < u) (hv : 0 < v) (h : u ≤ v) (hAB : B ≤ A) :
    mix u A B ≤ mix v A B := by
  unfold mix
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hAB)]

theorem exists_shift (hpq : p+q ≤ 2) : ∃ H : ℝ, 0 < H ∧ p ≤ H ∧ q ≤ H⁻¹ := by
  by_cases h : 1 < p
  · refine ⟨p, by linarith,le_rfl,?_⟩
    rw [← one_div, le_div_iff₀ (by linarith : 0 < p)]
    nlinarith only [mul_le_mul_of_nonneg_right hpq (by linarith : 0 ≤ p),sq_nonneg (p-1)]
  by_cases hk : 1 < q
  · refine ⟨q⁻¹,inv_pos.mpr (by linarith),?_,by simp⟩
    rw [← one_div, le_div_iff₀ (by linarith : 0 < q)]
    nlinarith only [mul_le_mul_of_nonneg_right hpq (by linarith : 0 ≤ q),sq_nonneg (q-1)]
  exact ⟨1,one_pos,le_of_not_gt h,by simpa using le_of_not_gt hk⟩

theorem odds_shift (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : u*v ≤ w^2) {k : ℝ} (hk : 0 ≤ k) :
    ∃ H : ℝ, 0 < H ∧ 1+k*(1-w/u) ≤ H ∧ 1+k*(1-w/v) ≤ H⁻¹ := by
  have hm : 2*(u*v) ≤ w*(u+v) := by
    have h₁ : 4*(u*v)^2 ≤ w^2 * (u+v)^2 := by
      linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ u*v),
        mul_nonneg (sq_nonneg w) (sq_nonneg (u-v))]
    nlinarith only [h₁,show 0 ≤ w*(u+v) by positivity]
  have h₂ : 2 ≤ w/u + w/v := by field_simp; linarith only [hm]
  apply exists_shift
  linarith only [mul_le_mul_of_nonneg_left h₂ hk]

end
end IsingStability.Stopped.DSS
