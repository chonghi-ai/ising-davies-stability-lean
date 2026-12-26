import Ent30Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)

theorem xlog_mul (a x : ℝ) :
    a*x*Real.log (a*x) = a*(x*Real.log x) + (a*Real.log a)*x := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.log_mul ha hx]
  ring

theorem H_mul (a : ℝ) : H p (fun i => a * f i) = a * H p f := by
  have he : ∑ i, p i * (a*f i) = a * ∑ i, p i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [H,he,xlog_mul]
  rw [Finset.sum_congr (s₁ := Finset.univ) (f := fun i => p i *
      (a*(f i*Real.log (f i)) + a*Real.log a*f i))
    (g := fun i => a*(p i * (f i*Real.log (f i))) + a*Real.log a*(p i*f i)) rfl
    (fun i _ => by ring),Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring

theorem zero_ent (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, 0 ≤ p i)
    (hz : (∑ i, p i * f i) = 0) : H p f = 0 := by
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun i => p i * f i)
    (fun i _ => mul_nonneg (hp i) (hf i))).mp hz
  rw [H,hz,zero_mul,sub_zero]
  exact Finset.sum_eq_zero (fun i hi => by rw [←mul_assoc,he i hi,zero_mul])

theorem H_nn (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ H p f := by
  let m := ∑ i, p i * f i
  have h0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)
  rcases h0.eq_or_lt with hz | hm
  · rw [zero_ent p f hf hp hz.symm]
  have hw : ∑ i, p i * (m⁻¹ * f i) = 1 := by
    simp_rw [mul_left_comm (p _) m⁻¹,← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  have ht : 0 ≤ H p (fun i => m⁻¹ * f i) := by
    rw [H,hw,Real.log_one,mul_zero,sub_zero]
    exact (show (0:ℝ) ≤ (∑ i, p i * |m⁻¹ * f i - 1|)^2 / 2 by positivity).trans
      (entropy_pinsker p (fun i => m⁻¹ * f i)
        (fun i => mul_nonneg (inv_pos.mpr hm).le (hf i)) hn hp hw)
  rw [H_mul] at ht
  exact nonneg_of_mul_nonneg_right ht (inv_pos.mpr hm)

end
end IsingStability.Stopped.Ent
