import Ent30Scale

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {Ω : Type} [Fintype Ω] (p F : Ω → ℝ)

theorem tangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    m * (x*Real.log x - x*Real.log m) ≤ x^2 - x*m := by
  rcases hx.eq_or_lt with h|h
  · simp [←h]
  have ht := Real.log_le_sub_one_of_pos (div_pos h hm)
  rw [Real.log_div h.ne' hm.ne'] at ht
  have hp := mul_le_mul_of_nonneg_left ht hm.le
  rw [mul_sub m (_ / m) 1,mul_div_cancel₀ _ hm.ne',mul_one] at hp
  linarith only [mul_le_mul_of_nonneg_left hp h.le]

theorem ent_variance (f : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i)
    (hm : 0 < ∑ i, p i*f i) :
    (∑ i, p i*f i) * H p f ≤ (∑ i, p i*(f i)^2) - (∑ i, p i*f i)^2 := by
  let m := ∑ i, p i*f i
  have ht (i : Ω) : m * (p i*(f i * Real.log (f i)) - p i*f i*Real.log m) ≤
      p i*f i^2 - p i*f i*m := by
    linarith only [mul_le_mul_of_nonneg_left (tangent (hf i) (show 0 < m from hm)) (hp i)]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.sum_mul] at he
  rw [H,sq (∑ i, p i*f i)]
  exact he

theorem diameter_pair {u v D : ℝ} (h : (u-v)^2 ≤ D) (hd : 0 ≤ D) :
    (u^2 - v^2)^2 ≤ 2*D*(u^2+v^2) := by
  rw [sq_sub_sq,mul_pow]
  calc
    _ ≤ (u+v)^2 * D := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ _ := by linarith only [mul_nonneg hd (sq_nonneg (u-v))]

theorem diameter_var (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    {D : ℝ} (hd : 0 ≤ D)
    (hh : ∀ i j, 0 < p i → 0 < p j → (F i - F j)^2 ≤ D) :
    (∑ i, p i*(F i^2)^2) - (∑ i, p i*F i^2)^2 ≤ 2*D*(∑ i, p i*F i^2) := by
  have ht (i j : Ω) :
      p j * (F i^2)^2 - (2*F i^2) * (p j * F j^2) + p j * (F j^2)^2 ≤
      (2*D*F i^2) * p j + (2*D)*(p j*F j^2) ∨ p i = 0 := by
    rcases (hp i).eq_or_lt with hi|hi
    · exact Or.inr hi.symm
    left
    rcases (hp j).eq_or_lt with hj|hj
    · simp [←hj]
    linarith only [mul_le_mul_of_nonneg_left (diameter_pair (hh i j hi hj) hd) hj.le]
  let m := ∑ i, p i*F i^2
  let u := ∑ i, p i*(F i^2)^2
  have hu (i : Ω) :
      p i * (F i^2)^2 - 2 * m * (p i * F i^2) + p i * u ≤
        2*D*(p i * F i^2) + 2*D*m*p i := by
    rcases (hp i).eq_or_lt with hi|hi
    · simp [←hi]
    have hx := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (ht i j).resolve_right hi.ne')
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,hn] at hx
    dsimp [m,u]
    linarith only [mul_le_mul_of_nonneg_left hx hi.le]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,←Finset.mul_sum,hn] at he
  dsimp [m,u] at he
  linarith only [he]

theorem diameter (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    {D : ℝ} (hd : 0 ≤ D)
    (hh : ∀ i j, 0 < p i → 0 < p j → (F i - F j)^2 ≤ D) :
    H p (fun i => F i^2) ≤ 2*D := by
  have hf (i : Ω) : 0 ≤ F i^2 := sq_nonneg _
  have hm : 0 ≤ ∑ i, p i*F i^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)
  rcases hm.eq_or_lt with hz|hm
  · rw [zero_ent p _ hf hp hz.symm]
    positivity
  apply le_of_mul_le_mul_left _ hm
  rw [mul_comm _ (2*D)]
  exact (ent_variance p _ hp hf hm).trans (diameter_var p F hp hn hd hh)

end
end IsingStability.Stopped.Ent
