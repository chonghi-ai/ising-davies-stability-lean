import Ent30Flip
import Ent30Diameter

set_option autoImplicit false
namespace IsingStability.Stopped.Ent
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (p : Spin V → ℝ) (I : Finset V)
    (τ : Spin V) (F : Spin V → ℝ) {p₀ : ℝ} {n : ℕ}

theorem terminal_card (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (h₀ : 0 < p₀)
    (hs : ∀ x, if (∀ i, i ∉ I → x i = τ i) then p₀ ≤ p x else p x = 0) :
    H p (fun x => F x^2) ≤ (I.card:ℝ) * p₀⁻¹ *
      ∑ i ∈ I, ∑ x, p x * (F (fullFlip i x) - F x)^2 := by
  let G := fun i => (2*p₀)⁻¹ * turn p F i
  have hg (i : V) : 0 ≤ G i := mul_nonneg (by positivity) (turn_nn p F hp i)
  have mask (x : Spin V) (hl : 0 < p x) : ∀ i, i ∉ I → x i = τ i := by
    by_contra h
    have ht := hs x
    rw [ite_eq_right h] at ht
    exact hl.ne' ht
  let D := (I.card:ℝ) * ∑ i ∈ I, G i
  have hd : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hg i)
  have hh (x y : Spin V) (hx : 0 < p x) (hy : 0 < p y) : (F x-F y)^2 ≤ D :=
    path I τ F G hg (turn_bound p I τ F hp h₀ hs) I (Finset.Subset.refl I)
      x y (mask x hx) (fun i hi => (mask x hx i hi).trans (mask y hy i hi).symm)
  refine (diameter p F hp hn hd hh).trans_eq ?_
  dsimp only [D,G,turn]
  rw [← Finset.mul_sum,mul_inv_rev]
  ring

theorem terminal_strong (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (h₀ : 0 < p₀)
    (hN : I.card ≤ n)
    (hs : ∀ x, if (∀ i, i ∉ I → x i = τ i) then p₀ ≤ p x else p x = 0) :
    H p (fun x => F x^2) ≤ 2 * ((n:ℝ)+1) * p₀⁻¹ *
      ∑ i ∈ I, ∑ x, p x * (F (fullFlip i x) - F x)^2 := by
  apply (terminal_card p I τ F hp hn h₀ hs).trans
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => turn_nn p F hp i)
  exact mul_le_mul_of_nonneg_right (by
    linarith only [show (I.card:ℝ) ≤ n by exact_mod_cast hN,Nat.cast_nonneg (α := ℝ) n])
    (by positivity)

theorem terminal (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (h₀ : 0 < p₀)
    (hN : I.card ≤ n)
    (hs : ∀ x, if (∀ i, i ∉ I → x i = τ i) then p₀ ≤ p x else p x = 0) :
    H p (fun x => F x^2) ≤ 2 * ((n:ℝ)+1) * (p₀^2)⁻¹ *
      ∑ i ∈ I, ∑ x, p x * (F (fullFlip i x) - F x)^2 := by
  have ht := hs τ
  rw [ite_eq_left (fun _ _ => rfl)] at ht
  have h1 := ht.trans ((Finset.single_le_sum (f := p) (fun x _ => hp x)
    (Finset.mem_univ τ)).trans_eq hn)
  apply (terminal_strong p I τ F hp hn h₀ hN hs).trans
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => turn_nn p F hp i)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < p₀^2)
    (by nlinarith : p₀^2 ≤ p₀)

end
end IsingStability.Stopped.Ent
