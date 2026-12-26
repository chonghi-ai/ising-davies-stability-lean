import Minus31List
import Minus31Gain

set_option autoImplicit false
namespace IsingStability.Stopped.Susc.Free.SL.Minus
noncomputable section
open Classical
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
variable (p q : L → V) (b : V) (E : Finset L)

theorem packing {X : Finset (State V L)} (U : Finset V) {n k : ℕ}
    (hb : b ∉ U) (hx : X ⊆ admissible p q b E)
    (hn : ∀ z ∈ X, (inside p q b U z.2).card = n)
    (hk : ∀ z ∈ X, (cut p q (inside p q b U z.2) z.2).card ≤ k)
    {u : ℝ} (hu : 0 ≤ u) (h : ℝ) :
    ∑ z ∈ X, weight u h z ≤
      Real.exp (-2*h*n) * (max 1 u * (Fintype.card L + (1:ℝ)))^k *
        ∑ z ∈ admissible p q b E, weight u h z := by
  let S (z : State V L) := inside p q b U z.2
  let send (z : State V L) := (record (cut p q (S z) z.2) k, swap p q (S z) z)
  let c := Real.exp (-2*h*n) * max 1 u ^ k
  have hp : 0 ≤ c := by unfold c; positivity
  let Y := (Finset.univ : Finset (Fin k → Option L)) ×ˢ admissible p q b E
  have hi : ∑ z ∈ X, weight u h z ≤ ∑ y ∈ Y, c * weight u h y.2 := by
    apply Finset.sum_le_sum_of_injOn send
    · intro z hz y hy he
      have hB := record_inj (hk z hz) (hk y hy) (congrArg Prod.fst he)
      have hw : swap p q (S z) z = swap p q (S y) y := congrArg Prod.snd he
      have h1 := decode p q b U z
      have h2 := decode p q b U y
      dsimp only at h1 h2
      rw [hB,hw] at h1
      exact h1.symm.trans h2
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,closed p q b E (hx hz)
        (fun h' => hb (Finset.mem_filter.mp h').1)⟩
    · intro z hz
      have he := gain p q b E (hx hz) U u h
      dsimp only at he
      rw [he,hn z hz]
      apply mul_le_mul_of_nonneg_right _ (weight_nn hu h _)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (pow_le_pow_left₀ hu (le_max_right 1 u) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hk z hz))
    exact fun y _ _ => mul_nonneg hp (weight_nn hu h _)
  apply hi.trans_eq
  rw [Finset.sum_product]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  push_cast
  rw [mul_pow]
  unfold c
  ring

end
end IsingStability.Stopped.Susc.Free.SL.Minus
