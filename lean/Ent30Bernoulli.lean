import Ent30Flip
import Ent30Diameter
import Wing30Test

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

open Wing
variable {V : Type} [DecidableEq V]

theorem two_spins (i : V) (x y : Spin V) (ha : ∀ j, j ≠ i → x j = y j) :
    x = y ∨ x = fullFlip i y := by
  by_cases h : x i = y i
  · exact Or.inl (funext (fun j => if he : j = i then he.symm ▸ h else ha j he))
  right
  have hx : x i = !(y i) := by cases h₁ : x i <;> cases h₂ : y i <;> simp_all
  funext j
  by_cases hj : j = i
  · subst j
    simp [fullFlip,hx]
  simpa only [fullFlip,Equiv.coe_fn_mk,Function.update_of_ne hj] using ha j hj

variable [Fintype V] (p : Spin V → ℝ) (F : Spin V → ℝ) (i : V)

theorem bernoulli (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hf : ∀ x y, 0 < p x → 0 < p y → ∀ j, j ≠ i → x j = y j) :
    H p (fun x => F x^2) ≤ 2 * grad p F i := by
  apply diameter p F hp hn (D := grad p F i) (turn_nn p F hp i)
  intro x y hx hy
  calc
    _ = ∑ z, p z * (F x-F y)^2 := by rw [←Finset.sum_mul,hn,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z _ => ?_
      rcases (hp z).eq_or_lt with hz|hz
      · simp [←hz]
      apply mul_le_mul_of_nonneg_left _ hz.le
      rcases two_spins i x z (hf x z hx hz) with rfl|rfl <;>
        rcases two_spins i y _ (hf y _ hy hz) with hyz|hyz <;>
        rw [hyz] <;> first | exact le_of_eq (sub_sq_comm _ _) | simp [sq_nonneg]

variable {d L : ℕ} (h β : ℝ) (τ : Spin (TorusSite d L))

theorem pin_support (I : Finset (TorusSite d L)) {x : Spin (TorusSite d L)}
    (hx : 0 < pin 0 h β I τ x) : ∀ i, i ∉ I → x i = τ i := by
  by_contra hn
  rw [pin,ite_eq_right hn] at hx
  exact lt_irrefl _ hx

theorem singleton_product (j : TorusSite d L) :
    Geo.P (Test 0 h β) {j} 2 := by
  rintro A W ⟨η,G,rfl,rfl⟩
  rw [Finset.sum_singleton]
  apply bernoulli _ G j (pin_nn _ _ _ _ _) (pin_one _ _ _ _ _)
  intro x y hx hy k hk
  have he : k ∉ ({j} : Finset (TorusSite d L)) := by simpa using hk
  exact (pin_support _ _ η _ hx k he).trans (pin_support _ _ η _ hy k he).symm

theorem empty_product :
    Geo.P (Test 0 h β) (∅ : Finset (TorusSite d L)) 2 := by
  rintro A W ⟨η,G,rfl,rfl⟩
  rw [Finset.sum_empty]
  apply diameter _ _ (pin_nn _ _ _ _ _) (pin_one _ _ _ _ _) le_rfl
  intro x y hx hy
  have he : x = y := funext fun j => (pin_support _ _ η _ hx j (Finset.notMem_empty j)).trans
    (pin_support _ _ η _ hy j (Finset.notMem_empty j)).symm
  simp [he]

end
end IsingStability.Stopped.Ent
