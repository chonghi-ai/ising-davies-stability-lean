import Ghost27Site
import Plus27Weights

set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section
namespace Susc.Free.Pei
open SL
variable {V W I T : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem log_twin (p q : I → V) (E : Finset I) {K : ℝ} (hK : 0 ≤ K) :
    Twin (logWt p q K E) :=
  twin_sum E (fun e x => K * (spinSign (x (p e)) * spinSign (x (q e))))
    fun _ _ => twin_term ((sign_at _).mul (sign_at _)) hK

theorem corr_mono (p q : I → V) {E F : Finset I} {K : ℝ} (hK : 0 ≤ K) (h : E ⊆ F)
    (u v : V) : SL.corr p q K E u v ≤ SL.corr p q K F u v := by
  classical
  have he (x) : logWt p q K F x = logWt p q K E x +
      exponent (F \ E) (fun e y => spinSign (y (p e)) * spinSign (y (q e))) (fun _ => 1) K x := by
    simp only [logWt,exponent,mul_one]
    rw [add_comm,Finset.sum_sdiff h]
  simp only [SL.corr,he]
  exact exponent_increase _ (fun e => (sign_at (p e)).mul (sign_at (q e)))
    (fun _ => zero_le_one) hK ((sign_at u).mul (sign_at v)) (log_twin p q E hK)

theorem corr_embedded [DecidableEq T] {p q : I → V} {r s : T → W}
    (E : Finset I) (F : Finset T) {K : ℝ} (hK : 0 ≤ K)
    (f : V → W) (g : I → T) (hf : Function.Injective f) (hg : Function.Injective g)
    (he : ∀ i ∈ E, g i ∈ F) (hp : ∀ i, r (g i) = f (p i)) (hq : ∀ i, s (g i) = f (q i))
    (u v : V) : SL.corr p q K E u v ≤ SL.corr r s K F (f u) (f v) := by
  have hi : E.image g ⊆ F := Finset.image_subset_iff.mpr he
  refine le_trans (le_of_eq ?_) (corr_mono r s hK hi _ _)
  have hx (x : Spin W) : logWt r s K (E.image g) x = logWt p q K E (x ∘ f) := by
    rw [logWt,Finset.sum_image hg.injOn]
    simp only [hp,hq,logWt,Function.comp_apply]
  let a (x : Spin V) := spinSign (x u) * spinSign (x v) * Real.exp (logWt p q K E x)
  let b (x : Spin V) := Real.exp (logWt p q K E x)
  simp only [SL.corr,hx]
  symm
  change (∑ x : Spin W, a (x ∘ f)) / (∑ x : Spin W, b (x ∘ f)) =
    (∑ y : Spin V, a y) / (∑ y : Spin V, b y)
  have hV : (Fintype.card (Spin V) : ℝ) ≠ 0 := by positivity
  have hW : (Fintype.card (Spin W) : ℝ) ≠ 0 := by positivity
  rw [← mul_div_mul_left _ _ hV,restriction hf a,restriction hf b,mul_div_mul_left _ _ hW]

end Susc.Free.Pei
end
end IsingStability.Stopped
