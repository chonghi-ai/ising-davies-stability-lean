import Ent30Path

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (p : Spin V → ℝ) (I : Finset V)
    (τ : Spin V) (F : Spin V → ℝ) {p₀ : ℝ} {n : ℕ}

def turn (i : V) : ℝ := ∑ x, p x * (F (fullFlip i x) - F x)^2

theorem turn_nn (hp : ∀ x, 0 ≤ p x) (i : V) : 0 ≤ turn p F i :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)

theorem turn_pair (hp : ∀ x, 0 ≤ p x) (x : Spin V) (i : V) :
    (p x + p (fullFlip i x)) * (F (fullFlip i x) - F x)^2 ≤ turn p F i := by
  have hne : x ≠ fullFlip i x := by
    intro h
    have he := congrFun h i
    simp [fullFlip] at he
  let g (y : Spin V) := p y * (F (fullFlip i y) - F y)^2
  have he := Finset.sum_le_sum_of_subset_of_nonneg
    (f := g) (Finset.subset_univ ({x, fullFlip i x} : Finset (Spin V)))
    (fun z _ _ => mul_nonneg (hp z) (sq_nonneg _))
  rw [Finset.sum_pair hne] at he
  have hi : fullFlip i (fullFlip i x) = x := fullFlip_involutive i x
  simp only [g,hi] at he
  rw [sub_sq_comm (F x),←add_mul] at he
  exact he

theorem turn_bound (hp : ∀ x, 0 ≤ p x) (h₀ : 0 < p₀)
    (hs : ∀ x, if (∀ i, i ∉ I → x i = τ i) then p₀ ≤ p x else p x = 0)
    (x : Spin V) (hx : ∀ i, i ∉ I → x i = τ i) (i : V) (hi : i ∈ I) :
    (F (fullFlip i x) - F x)^2 ≤ (2*p₀)⁻¹ * turn p F i := by
  have h₁ := hs x
  rw [ite_eq_left hx] at h₁
  have he : ∀ j, j ∉ I → fullFlip i x j = τ j := by
    intro j hj
    simpa only [fullFlip,Equiv.coe_fn_mk,Function.update_of_ne (show j ≠ i from
      fun h => hj (h.symm ▸ hi))] using hx j hj
  have h₂ := hs (fullFlip i x)
  rw [ite_eq_left he] at h₂
  rw [le_inv_mul_iff₀ (by positivity : 0 < 2*p₀)]
  exact (mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂] : 2*p₀ ≤ p x + p (fullFlip i x))
    (sq_nonneg _)).trans (turn_pair p F hp x i)

end
end IsingStability.Stopped.Ent
