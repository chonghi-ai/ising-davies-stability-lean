import ZeroBath

/-! # A centred label Gram matrix for pinching minus a fraction of identity -/
set_option autoImplicit false
namespace IsingStability.Stopped
noncomputable section

variable {V W : Type} [DecidableEq W] (p : V → W) (s : Finset W)

def zeroBathWeight (x y : W) := (if x = y then 1 else 0 : ℝ) - (s.card:ℝ)⁻¹

theorem zeroBathGram (x y : W) (hx : x ∈ s) (hy : y ∈ s) :
    (∑ z ∈ s, zeroBathWeight s x z * zeroBathWeight s y z) = zeroBathWeight s x y := by
  have hs : (s.card:ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x,hx⟩).ne'
  simp only [zeroBathWeight,sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,
    mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq,hx,hy,↓reduceIte,
    Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ hs]
  simp

def zeroBathRemainder (M : Block V) : Block V :=
  Matrix.of fun x y => zeroBathWeight s (p x) (p y) • M x y

theorem zeroBathRemainder_apply (M : Block V) (x y : V) :
    zeroBathRemainder p s M x y = zeroBathWeight s (p x) (p y) • M x y := rfl

theorem zeroBathRemainder_gram (hp : ∀ x, p x ∈ s) (v : V → ℂ) :
    zeroBathRemainder p s (pureBlock v) =
      ∑ z ∈ s, pureBlock (fun x => zeroBathWeight s (p x) z • v x) := by
  ext x y
  rw [Matrix.sum_apply,zeroBathRemainder_apply,pureBlock_apply,
    ← zeroBathGram s _ _ (hp x) (hp y),Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro z _
  rw [pureBlock_apply,star_smul,star_trivial (zeroBathWeight s (p y) z),smul_mul_assoc,mul_smul_comm,smul_smul]

theorem zeroBathRemainder_psd [Fintype V] (hp : ∀ x, p x ∈ s) (v : V → ℂ) :
    psd (zeroBathRemainder p s (pureBlock v)) := by
  rw [zeroBathRemainder_gram p s hp]
  suffices h : ∀ a : Finset W, psd (∑ z ∈ a, pureBlock
      (fun x => zeroBathWeight s (p x) z • v x)) from h s
  intro a
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact psd_zero
  | @insert b a hb ih =>
    rw [Finset.sum_insert hb]
    exact psd_add (pureBlock_psd _) ih

end
end IsingStability.Stopped
