import Cov30Odds

set_option autoImplicit false
namespace IsingStability.Stopped.DSS
noncomputable section

variable {u v w t H A B : ℝ}

def alpha (w t : ℝ) := (1+w)/(1+t*w)

theorem alpha_bounds (hw : 0 < w) (ht : 1 ≤ t) :
    0 ≤ alpha w t ∧ 0 ≤ 1-alpha w t := by
  have h : 0 < t := by linarith
  unfold alpha
  refine ⟨by positivity,sub_nonneg.mpr ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht hw.le]

theorem mix_upper (hu : 0 < u) (hw : 0 < w) (ht : 1 ≤ t) (hH : 0 < H) (hAB : B ≤ A)
    (hp : 1+(t-1)/(1+t*w)*(1-w/u) ≤ H) :
    mix (u*t) A B ≤ alpha w t * mix (u*H) A B + (1-alpha w t)*A := by
  have h : 0 < t := by linarith
  have he (r : ℝ) (hr : 0 < r) : mix r A B = A - (A-B)/(1+r) := by
    unfold mix
    field_simp
    ring
  rw [he _ (by positivity),he _ (by positivity)]
  have hm : alpha w t * ((A-B)/(1+u*H)) ≤ (A-B)/(1+u*t) := by
    have hq : alpha w t * (1+u*t) ≤ 1+u*H := by
      unfold alpha
      field_simp at hp ⊢
      linarith only [hp]
    have hz := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hAB)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hz]
  linarith only [hm]

theorem mix_ref (hw : 0 < w) (ht : 1 ≤ t) (A B : ℝ) :
    mix (w*t) A B = alpha w t * mix w A B + (1-alpha w t)*A := by
  have h : 0 < t := by linarith
  unfold alpha mix
  field_simp
  ring

end
end IsingStability.Stopped.DSS
