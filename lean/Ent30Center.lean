import Ent30Means

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (f : Ω → ℝ)
  {ε : ℝ}

theorem error_bound {d u v P Q ε : ℝ}
    (h : |d| ≤ ε * (P * Q)) :
    d * (u*v) ≤ ε * ((P*|u|) * (Q*|v|)) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg u) (abs_nonneg v))).trans_eq
    (by ring)

theorem product_bound (u : X → ℝ) (v : Y → ℝ)
    (hr : ∀ a b, |mass p (fun i => (x i,y i)) (a,b) - mass p x a * mass p y b| ≤
      ε * (mass p x a * mass p y b))
    (hx : ∑ a, mass p x a * u a = 0) :
    ∑ i, p i * (u (x i) * v (y i)) ≤
      ε * ((∑ a, mass p x a * |u a|) * (∑ b, mass p y b * |v b|)) := by
  have h₁ := mass_sum p (fun i => (x i,y i)) (fun z => u z.1 * v z.2)
  rw [Fintype.sum_prod_type] at h₁
  have h0 : (∑ a, ∑ b, (mass p x a * mass p y b) * (u a * v b)) = 0 := by
    calc
      _ = (∑ a, mass p x a * u a) * ∑ b, mass p y b * v b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [hx,zero_mul]
  rw [← h₁, ← sub_zero (∑ a, ∑ b, _), ← h0, ←Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← sub_mul]
  exact error_bound (hr a b)

theorem center_bound (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i)
    (hm : ∑ i, p i*f i = 1) (he : 0 ≤ ε)
    (hr : ∀ a b, |mass p (fun i => (x i,y i)) (a,b) - mass p x a * mass p y b| ≤
      ε * (mass p x a * mass p y b)) :
    ∑ i, p i * ((avg p x f (x i) - 1) * (avg p y f (y i) - 1)) ≤
      ε * (H (mass p x) (avg p x f) + H (mass p y) (avg p y f)) := by
  refine (product_bound p x y (fun a => avg p x f a - 1)
    (fun b => avg p y f b - 1) hr (center_sum p x f hp hn hm)).trans ?_
  apply mul_le_mul_of_nonneg_left _ he
  linarith only [push_sq p x f hp hn hf hm,push_sq p y f hp hn hf hm,
    sq_nonneg ((∑ a, mass p x a * |avg p x f a - 1|) - (∑ b, mass p y b * |avg p y f b - 1|))]

end
end IsingStability.Stopped.Ent
