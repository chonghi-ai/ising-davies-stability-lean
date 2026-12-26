import Ent30Means

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (f : Ω → ℝ)
  {ε : ℝ}

theorem scalar_kl {t u v : ℝ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    t * Real.log u + t * Real.log v ≤ t * Real.log t + u*v - t := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hu hv) ht)
  rw [Real.log_div (mul_pos hu hv).ne' ht.ne',Real.log_mul hu.ne' hv.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub t (_ / t) 1,mul_div_cancel₀ _ ht.ne'] at h₁
  linarith

theorem gibbs_point {w t u v : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < w → 0 < t → 0 < u ∧ 0 < v) :
    w*(t * Real.log u) + w*(t * Real.log v) ≤
      w*(t * Real.log t) + w*(u*v) - w*t := by
  rcases hw.eq_or_lt with hz|hw
  · simp [←hz]
  rcases ht.eq_or_lt with hz|ht
  · simpa [←hz] using mul_nonneg hw.le (mul_nonneg hu hv)
  obtain ⟨h1,h2⟩ := hp hw ht
  simpa only [mul_sub,mul_add] using mul_le_mul_of_nonneg_left (scalar_kl ht h1 h2) hw.le

theorem gibbs_bound (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (hm : ∑ i, p i*f i = 1) :
    H (mass p x) (avg p x f) + H (mass p y) (avg p y f) ≤ H p f +
      (∑ i, p i * (avg p x f (x i) * avg p y f (y i))) - 1 := by
  have hx := push_log p x f hp hm
  have hy := push_log p y f hp hm
  have he : H p f = ∑ i, p i * (f i * Real.log (f i)) := by
    rw [H,hm,Real.log_one,mul_zero,sub_zero]
  rw [←hx,←hy,he,←hm,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ =>
    gibbs_point (hp i) (hf i) (avg_nn p x f hp hf _) (avg_nn p y f hp hf _) ?_
  exact fun hi ht => ⟨avg_pos p x f hp hf hi ht,avg_pos p y f hp hf hi ht⟩

end
end IsingStability.Stopped.Ent
