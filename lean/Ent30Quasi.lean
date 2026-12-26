import Ent30Scale
import Ent30Gibbs
import Ent30Center

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (f : Ω → ℝ)
  {ε : ℝ}

theorem center_eq (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hm : ∑ i, p i*f i = 1) :
    (∑ i, p i * ((avg p x f (x i) - 1) * (avg p y f (y i) - 1))) =
      (∑ i, p i * (avg p x f (x i) * avg p y f (y i))) - 1 := by
  have hx := (mass_sum p x (avg p x f)).symm.trans ((avg_sum p x f hp).trans hm)
  have hy := (mass_sum p y (avg p y f)).symm.trans ((avg_sum p y f hp).trans hm)
  simp only [sub_mul,mul_sub,one_mul,mul_one,Finset.sum_sub_distrib,hx,hy,hn,sub_self,sub_zero]

theorem quasi_normalized (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i)
    (hm : ∑ i, p i*f i = 1) (he : 0 ≤ ε) (he' : ε < 1/2)
    (hr : ∀ a b, |mass p (fun i => (x i,y i)) (a,b) - mass p x a * mass p y b| ≤
      ε * (mass p x a * mass p y b)) :
    H p f ≤ (1-ε)/(1-2*ε) *
      ((∑ a, mass p x a * H (cond p x a) f) + (∑ b, mass p y b * H (cond p y b) f)) := by
  have hh := center_bound p x y f hp hn hf hm he hr
  rw [center_eq p x y f hp hn hm] at hh
  have hd : 0 < 1 - 2*ε := by linarith only [he']
  rw [chain p x f hp,chain p y f hp,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [hh,gibbs_bound p x y f hp hf hm]

theorem quasi (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i)
    (he : 0 ≤ ε) (he' : ε < 1/2)
    (hr : ∀ a b, |mass p (fun i => (x i,y i)) (a,b) - mass p x a * mass p y b| ≤
      ε * (mass p x a * mass p y b)) :
    H p f ≤ (1-ε)/(1-2*ε) *
      ((∑ a, mass p x a * H (cond p x a) f) + (∑ b, mass p y b * H (cond p y b) f)) := by
  let m := ∑ i, p i*f i
  have h0 : 0 ≤ m := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)
  rcases h0.eq_or_lt with hz | hm
  · have hu := zero_ent p f hf hp hz.symm
    have hx := zero_ent (mass p x) (avg p x f) (avg_nn p x f hp hf) (mass_nn p x hp)
      ((avg_sum p x f hp).trans hz.symm)
    have hy := zero_ent (mass p y) (avg p y f) (avg_nn p y f hp hf) (mass_nn p y hp)
      ((avg_sum p y f hp).trans hz.symm)
    simp only [chain p x f hp,chain p y f hp,hu,hx,hy,sub_zero,add_zero,mul_zero,le_refl]
  have hw : ∑ i, p i * (m⁻¹ * f i) = 1 := by
    simp_rw [mul_left_comm (p _) m⁻¹,← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  have ht := quasi_normalized p x y (fun i => m⁻¹ * f i) hp hn
    (fun i => mul_nonneg (inv_pos.mpr hm).le (hf i)) hw he he' hr
  simp_rw [H_mul,mul_left_comm (mass p x _) m⁻¹,mul_left_comm (mass p y _) m⁻¹,
    ← Finset.mul_sum,← mul_add,mul_left_comm ((1-ε)/(1-2*ε)) m⁻¹] at ht
  exact le_of_mul_le_mul_left ht (inv_pos.mpr hm)

end
end IsingStability.Stopped.Ent
