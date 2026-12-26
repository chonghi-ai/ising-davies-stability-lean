import Wing30Test

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

def cost (m x : ℝ) := x*Real.log x - x*Real.log m - x + m

theorem cost_nn {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    0 ≤ cost m x := by
  rcases hx.eq_or_lt with hz|hh
  · simpa [cost,←hz] using hm.le
  have h := Real.log_le_sub_one_of_pos (div_pos hm hh)
  rw [Real.log_div hm.ne' hh.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hh.le
  rw [mul_sub x (_ / x) 1,mul_div_cancel₀ _ hh.ne',mul_one] at h'
  unfold cost
  linarith only [h']

variable {Ω : Type} [Fintype Ω] (p q f : Ω → ℝ)

theorem cost_eq (hn : ∑ i,p i = 1) (m : ℝ) :
    ∑ i, p i * cost m (f i) = H p f + cost m (∑ i, p i * f i) := by
  simp only [cost,H,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul,hn]
  ring

theorem compare (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hnq : ∑ i, q i = 1) (hf : ∀ i, 0 ≤ f i)
    {C : ℝ} (hc : 0 ≤ C) (hr : ∀ i, p i ≤ C * q i) :
    H p f ≤ C * H q f := by
  let m := ∑ i, q i*f i
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (hf i)
  rcases hm.eq_or_lt with hz|hm
  · have hu : (∑ i, p i*f i) = 0 := by
      have h := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => mul_le_mul_of_nonneg_right (hr i) (hf i))
      simp_rw [mul_assoc C,←Finset.mul_sum] at h
      rw [show (∑ i, q i*f i) = 0 from hz.symm,mul_zero] at h
      exact le_antisymm h (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i))
    rw [zero_ent p f hf hp hu]
    exact mul_nonneg hc (H_nn q f hq hnq hf)
  calc
    _ ≤ ∑ i, p i * cost m (f i) := by
        rw [cost_eq p f hn]
        exact le_add_of_nonneg_right (cost_nn hm
          (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)))
    _ ≤ C * ∑ i, q i * cost m (f i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (hr i)
          (cost_nn hm (hf i))).trans_eq (mul_assoc _ _ _)
    _ = _ := by
        rw [cost_eq q f hnq]
        simp only [m,cost,sub_self,zero_sub,neg_add_cancel,add_zero]

open Wing
variable {V : Type} [Fintype V] [DecidableEq V]

theorem perturb (p q : Spin V → ℝ) (I : Finset V) (F : Spin V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x) (hnq : ∑ x, q x = 1)
    {C D : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D) (hr : ∀ x, p x ≤ C*q x)
    (hs : ∀ x, q x ≤ D*p x)
    (hprod : H q (fun x => F x^2) ≤ 2 * ∑ i ∈ I, grad q F i) :
    H p (fun x => F x^2) ≤ (2*C*D) * ∑ i ∈ I, grad p F i := by
  have he : ∑ i ∈ I, grad q F i ≤ D * ∑ i ∈ I, grad p F i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [grad,grad,Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (hs x)
      (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
  exact (compare p q _ hp hn hq hnq (fun x => sq_nonneg (F x)) hC hr).trans
    ((mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 2))) hC).trans_eq (by ring))

end
end IsingStability.Stopped.Ent
