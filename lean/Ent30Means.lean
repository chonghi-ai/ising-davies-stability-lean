import Ent30Defs

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {Ω X : Type} [Fintype Ω] [DecidableEq X]
  (p : Ω → ℝ) (x : Ω → X) (f : Ω → ℝ)

theorem avg_nn (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) (a : X) :
    0 ≤ avg p x f a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (cond_nn p x hp a i) (hf i)

theorem avg_pos (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, 0 ≤ f i) {i : Ω}
    (hi : 0 < p i) (ht : 0 < f i) :
    0 < avg p x f (x i) := by
  have hc : 0 < cond p x (x i) i := by
    rw [cond,ite_eq_left rfl]
    exact div_pos hi (hi.trans_le (atom_le p x hp i))
  exact (mul_pos hc ht).trans_le
    (Finset.single_le_sum (s := Finset.univ) (f := fun j => cond p x (x i) j * f j)
      (fun j _ => mul_nonneg (cond_nn p x hp _ j) (hf j)) (Finset.mem_univ i))

variable [Fintype X]

theorem disintegrate (hp : ∀ i, 0 ≤ p i) :
    ∑ a, mass p x a * (∑ i, cond p x a i * f i) = ∑ i, p i * f i := by
  simpa using cond_sum p x hp f (fun _ => 1)

theorem avg_sum (hp : ∀ i, 0 ≤ p i) :
    ∑ a, mass p x a * avg p x f a = ∑ i, p i * f i :=
  disintegrate p x f hp

theorem center_sum (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hm : ∑ i, p i * f i = 1) :
    ∑ a, mass p x a * (avg p x f a - 1) = 0 := by
  simp_rw [mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,avg_sum p x f hp,mass_one p x hn,hm,sub_self]

theorem chain (hp : ∀ i, 0 ≤ p i) :
    ∑ a, mass p x a * H (cond p x a) f =
      H p f - H (mass p x) (avg p x f) := by
  unfold H
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,disintegrate p x _ hp,avg_sum p x f hp]
  unfold avg
  ring

theorem push_log (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i * f i = 1) :
    ∑ i, p i * (f i * Real.log (avg p x f (x i))) =
      H (mass p x) (avg p x f) := by
  rw [H,avg_sum p x f hp,hm,Real.log_one,mul_zero,sub_zero]
  exact (cond_sum p x hp f (fun a => Real.log (avg p x f a))).symm

theorem push_sq (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i)
    (hm : ∑ i, p i * f i = 1) :
    (∑ a, mass p x a * |avg p x f a - 1|)^2 / 2 ≤ H (mass p x) (avg p x f) := by
  rw [H,avg_sum p x f hp,hm,Real.log_one,mul_zero,sub_zero]
  exact entropy_pinsker _ _ (avg_nn p x f hp hf) (mass_one p x hn)
    (mass_nn p x hp) ((avg_sum p x f hp).trans hm)

end
end IsingStability.Stopped.Ent
